-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:17:39.374059+00:00
-- url     : https://prove2.me/submissions/821bad15-d012-4e71-82e3-ae00bfe77505

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision

open TransvCZAlmostGood
open Classical

namespace A4Sd

variable {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]

lemma dimSD (ρ : SD X) : dim ρ = ρ.1.card - 1 := rfl

lemma card_pos (ρ : SD X) : 0 < ρ.1.card := Finset.card_pos.mpr ρ.2.1

lemma isChain (ρ : SD X) : IsChain (· ≤ ·) (ρ.1 : Set X) := ρ.2.2

/-- The top element of a chain is its carrier. -/
lemma carrier_eq (ρ : SD X) {m : X} (hm : m ∈ ρ.1) (htop : ∀ v ∈ ρ.1, v ≤ m) :
    carrier ρ = m :=
  le_antisymm (htop _ (carrier_mem ρ)) (le_carrier ρ hm)

variable (hX : IsRegularCellPoset X)
include hX

lemma dim_lt {a b : X} (h : a < b) : dim a < dim b := hX.dim_strictMono h

lemma dim_le {a b : X} (h : a ≤ b) : dim a ≤ dim b := hX.dim_strictMono.monotone h

/-- `dim` is injective on a chain. -/
lemma dim_inj (s : Finset X) (hs : IsChain (· ≤ ·) (s : Set X)) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (h : dim a = dim b) : a = b := by
  by_contra hne
  rcases hs ha hb hne with h1 | h1
  · have := dim_lt hX (lt_of_le_of_ne h1 hne); omega
  · have := dim_lt hX (lt_of_le_of_ne h1 (Ne.symm hne)); omega

/-- Elements of a chain comparable by dimension. -/
lemma lt_of_dim_lt (s : Finset X) (hs : IsChain (· ≤ ·) (s : Set X)) {a b : X} (ha : a ∈ s)
    (hb : b ∈ s) (h : dim a < dim b) : a < b := by
  have hne : a ≠ b := by intro e; rw [e] at h; omega
  rcases hs ha hb hne with h1 | h1
  · exact lt_of_le_of_ne h1 hne
  · have := dim_le hX h1; omega

lemma card_le (ρ : SD X) : ρ.1.card ≤ dim (carrier ρ) + 1 := by
  have hinj : Set.InjOn (fun a => dim a) (ρ.1 : Set X) := fun a ha b hb h =>
    dim_inj hX ρ.1 ρ.2.2 ha hb h
  have hsub : ρ.1.image (fun a => dim a) ⊆ Finset.range (dim (carrier ρ) + 1) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have := dim_le hX (le_carrier ρ ha)
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  exact this

/-- A full chain attains every dimension up to that of its top cell. -/
lemma full_attains (ρ : SD X) (hfull : ρ.1.card = dim (carrier ρ) + 1) (k : ℕ)
    (hk : k ≤ dim (carrier ρ)) : ∃ a ∈ ρ.1, dim a = k := by
  have hinj : Set.InjOn (fun a => dim a) (ρ.1 : Set X) := fun a ha b hb h =>
    dim_inj hX ρ.1 ρ.2.2 ha hb h
  have hsub : ρ.1.image (fun a => dim a) ⊆ Finset.range (dim (carrier ρ) + 1) := by
    intro k hk
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    have := dim_le hX (le_carrier ρ ha)
    omega
  have heq : ρ.1.image (fun a => dim a) = Finset.range (dim (carrier ρ) + 1) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_range, hfull]
  have : k ∈ ρ.1.image (fun a => dim a) := by
    rw [heq, Finset.mem_range]; omega
  obtain ⟨a, ha, h⟩ := Finset.mem_image.mp this
  exact ⟨a, ha, h⟩


omit hX in
lemma lt_iff_ssub (τ ρ : SD X) : τ < ρ ↔ τ.1 ⊂ ρ.1 := Iff.rfl

omit hX in
lemma joined_iff (τ ρ : SD X) :
    TransvCZAlmostGood.Joined τ ρ ↔ τ.1 ⊂ ρ.1 ∧ ρ.1.card = τ.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [dimSD, dimSD, lt_iff_ssub]
  have := card_pos τ
  have := card_pos ρ
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

omit hX in
lemma full_iff (ρ : SD X) : dim ρ = dim (carrier ρ) ↔ ρ.1.card = dim (carrier ρ) + 1 := by
  rw [dimSD]; have := card_pos ρ; omega

omit hX in
/-- If `τ ⊆ ρ` and `ρ` has exactly one more element `v`, then `ρ = insert v τ`. -/
lemma eq_insert {s t : Finset X} {v : X} (hsub : s ⊆ t) (hcard : t.card = s.card + 1)
    (hv : v ∈ t) (hvs : v ∉ s) : t = insert v s := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hv
    · exact hsub hu
  · rw [Finset.card_insert_of_notMem hvs, hcard]

omit hX in
lemma exists_new {s t : Finset X} (hsub : s ⊂ t) (hcard : t.card = s.card + 1) :
    ∃ v, v ∈ t ∧ v ∉ s ∧ t = insert v s := by
  obtain ⟨v, hvt, hvs⟩ := Finset.exists_of_ssubset hsub
  exact ⟨v, hvt, hvs, eq_insert hsub.subset hcard hvt hvs⟩

omit hX in
lemma insert_chain {s : Finset X} (hs : IsChain (· ≤ ·) (s : Set X)) {v : X}
    (h : ∀ w ∈ s, v ≤ w ∨ w ≤ v) : IsChain (· ≤ ·) ((insert v s : Finset X) : Set X) := by
  rw [Finset.coe_insert]
  apply hs.insert
  intro b hb _
  exact h b hb

omit hX in
/-- The chain `τ ∪ {v}`. -/
noncomputable def insSD (τ : SD X) (v : X) (h : ∀ w ∈ τ.1, v ≤ w ∨ w ≤ v) : SD X :=
  ⟨insert v τ.1, ⟨Finset.insert_nonempty _ _, insert_chain τ.2.2 h⟩⟩

omit hX in
lemma insSD_val (τ : SD X) (v : X) (h : ∀ w ∈ τ.1, v ≤ w ∨ w ≤ v) :
    (insSD τ v h).1 = insert v τ.1 := rfl

omit hX in
lemma joined_insSD (τ : SD X) (v : X) (h : ∀ w ∈ τ.1, v ≤ w ∨ w ≤ v) (hv : v ∉ τ.1) :
    TransvCZAlmostGood.Joined τ (insSD τ v h) := by
  rw [joined_iff, insSD_val]
  exact ⟨Finset.ssubset_insert hv, Finset.card_insert_of_notMem hv⟩

/-- Case of a full chain `τ`: a full chain `ρ ⋗ τ` has a strictly larger carrier. -/
lemma caseA_lt (τ ρ : SD X) (hτc : τ.1.card = dim (carrier τ) + 1)
    (hJ : TransvCZAlmostGood.Joined τ ρ) (hfull : dim ρ = dim (carrier ρ)) :
    carrier τ < carrier ρ ∧ dim (carrier ρ) = dim (carrier τ) + 1 := by
  rw [joined_iff] at hJ
  rw [full_iff] at hfull
  have hle : carrier τ ≤ carrier ρ := le_carrier ρ (hJ.1.subset (carrier_mem τ))
  have hne : carrier τ ≠ carrier ρ := by
    intro h
    rw [← h] at hfull
    omega
  refine ⟨lt_of_le_of_ne hle hne, ?_⟩
  omega

/-- Case of a non-full chain `τ`: every full chain `ρ ⋗ τ` has the same carrier. -/
lemma caseB_car (τ ρ : SD X) (hτ : ¬ τ.1.card = dim (carrier τ) + 1)
    (hJ : TransvCZAlmostGood.Joined τ ρ) (hfull : dim ρ = dim (carrier ρ)) :
    carrier ρ = carrier τ := by
  rw [joined_iff] at hJ
  rw [full_iff] at hfull
  have hle : carrier τ ≤ carrier ρ := le_carrier ρ (hJ.1.subset (carrier_mem τ))
  by_contra hne
  have hlt : carrier τ < carrier ρ := lt_of_le_of_ne hle (Ne.symm hne)
  have hnot : carrier ρ ∉ τ.1 := fun h => lt_irrefl _ (lt_of_lt_of_le hlt (le_carrier τ h))
  have hins := eq_insert hJ.1.subset hJ.2 (carrier_mem ρ) hnot
  have hτpos := card_pos τ
  obtain ⟨a, ha, hda⟩ := full_attains hX ρ hfull (dim (carrier ρ) - 1) (by omega)
  have hane : a ≠ carrier ρ := by
    intro e; rw [e] at hda; omega
  have haτ : a ∈ τ.1 := by
    rw [hins] at ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact absurd h hane
    · exact h
  have h1 := dim_le hX (le_carrier τ haτ)
  have h2 := dim_lt hX hlt
  have h3 := card_le hX τ
  omega

/-- Case of a non-full chain `τ`: the full chains `ρ ⋗ τ` come in even number. -/
lemma caseB_even (τ : SD X) (hτ : ¬ τ.1.card = dim (carrier τ) + 1) :
    Even ((Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
      (fun ρ => dim ρ = dim (carrier ρ))).card := by
  have memS : ∀ ρ, ρ ∈ (Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
      (fun ρ => dim ρ = dim (carrier ρ)) ↔
      TransvCZAlmostGood.Joined τ ρ ∧ dim ρ = dim (carrier ρ) := by
    intro ρ; simp
  rcases ((Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
      (fun ρ => dim ρ = dim (carrier ρ))).eq_empty_or_nonempty with hS | ⟨ρ0, hρ0⟩
  · rw [hS]; simp
  obtain ⟨hJ0, hf0⟩ := (memS ρ0).mp hρ0
  have hcar0 := caseB_car hX τ ρ0 hτ hJ0 hf0
  have hJ0' := (joined_iff τ ρ0).mp hJ0
  have hf0' := (full_iff ρ0).mp hf0
  obtain ⟨v0, hv0ρ, hv0τ, hins0⟩ := exists_new hJ0'.1 hJ0'.2
  have hv0le : v0 ≤ carrier τ := hcar0 ▸ le_carrier ρ0 hv0ρ
  have hv0ne : v0 ≠ carrier τ := fun e => hv0τ (e ▸ carrier_mem τ)
  have hv0lt : v0 < carrier τ := lt_of_le_of_ne hv0le hv0ne
  have hdm : dim v0 < dim (carrier τ) := dim_lt hX hv0lt
  have hτcard : τ.1.card = dim (carrier τ) := by rw [hcar0] at hf0'; omega
  have hf0'' : ρ0.1.card = dim (carrier ρ0) + 1 := hf0'
  -- elements of `τ` are the elements of `ρ0` other than `v0`
  have memτ : ∀ u ∈ ρ0.1, u ≠ v0 → u ∈ τ.1 := by
    intro u hu hne
    rw [hins0] at hu
    rcases Finset.mem_insert.mp hu with h | h
    · exact absurd h hne
    · exact h
  -- no element of `τ` has dimension `dim v0`
  have noD : ∀ w ∈ τ.1, dim w ≠ dim v0 := by
    intro w hw hdw
    have : w = v0 := dim_inj hX ρ0.1 ρ0.2.2 (hJ0'.1.subset hw) hv0ρ hdw
    exact hv0τ (this ▸ hw)
  -- the element `b` of dimension `dim v0 + 1`
  obtain ⟨b, hbρ, hdb⟩ := full_attains hX ρ0 hf0'' (dim v0 + 1) (by rw [hcar0]; omega)
  have hbτ : b ∈ τ.1 := memτ b hbρ (by intro e; rw [e] at hdb; omega)
  have hbm : b ≤ carrier τ := le_carrier τ hbτ
  have above : ∀ w ∈ τ.1, dim v0 < dim w → b ≤ w := by
    intro w hw hdw
    rcases Nat.lt_or_ge (dim b) (dim w) with h | h
    · exact (lt_of_dim_lt hX τ.1 τ.2.2 hbτ hw h).le
    · exact le_of_eq (dim_inj hX τ.1 τ.2.2 hbτ hw (by omega))
  -- a chain `τ ∪ {v}` with `v ∉ τ`, `v < b` is a full chain `⋗ τ`
  have hfullins : ∀ (v : X) (h : ∀ w ∈ τ.1, v ≤ w ∨ w ≤ v), v ∉ τ.1 → v < b →
      insSD τ v h ∈ (Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
        (fun ρ => dim ρ = dim (carrier ρ)) := by
    intro v h hvτ hvb
    rw [memS]
    refine ⟨joined_insSD τ v h hvτ, ?_⟩
    have hc : carrier (insSD τ v h) = carrier τ := by
      apply carrier_eq _ (by rw [insSD_val]; exact Finset.mem_insert_of_mem (carrier_mem τ))
      intro u hu
      rw [insSD_val] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact (hvb.trans_le hbm).le
      · exact le_carrier τ hu
    rw [full_iff, hc, insSD_val, Finset.card_insert_of_notMem hvτ]
    omega
  -- every full `ρ ⋗ τ` is `τ ∪ {v}` with `dim v = dim v0` and `v < b`
  have hshape : ∀ ρ ∈ (Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
      (fun ρ => dim ρ = dim (carrier ρ)),
      ∃ v, v ∈ ρ.1 ∧ v ∉ τ.1 ∧ ρ.1 = insert v τ.1 ∧ dim v = dim v0 ∧ v < b := by
    intro ρ hρ
    obtain ⟨hJ, hf⟩ := (memS ρ).mp hρ
    have hc := caseB_car hX τ ρ hτ hJ hf
    have hJ' := (joined_iff τ ρ).mp hJ
    obtain ⟨v, hvρ, hvτ, hins⟩ := exists_new hJ'.1 hJ'.2
    have hf' := (full_iff ρ).mp hf
    obtain ⟨u, huρ, hdu⟩ := full_attains hX ρ hf' (dim v0) (by rw [hc]; omega)
    have hdv : dim v = dim v0 := by
      have huv : u = v := by
        rw [hins] at huρ
        rcases Finset.mem_insert.mp huρ with h | h
        · exact h
        · exact absurd hdu (noD u h)
      rw [← huv]; exact hdu
    have hvb : v < b := lt_of_dim_lt hX ρ.1 ρ.2.2 hvρ (hJ'.1.subset hbτ) (by omega)
    exact ⟨v, hvρ, hvτ, hins, hdv, hvb⟩
  have notin : ∀ v, dim v = dim v0 → v ∉ τ.1 := fun v hv hvτ => noD v hvτ hv
  have inj : ∀ (v1 v2 : X) (h1 : ∀ w ∈ τ.1, v1 ≤ w ∨ w ≤ v1) (h2 : ∀ w ∈ τ.1, v2 ≤ w ∨ w ≤ v2),
      v1 ∉ τ.1 → insSD τ v1 h1 = insSD τ v2 h2 → v1 = v2 := by
    intro v1 v2 h1 h2 hv1 he
    have := congrArg Subtype.val he
    rw [insSD_val, insSD_val] at this
    have hm : v1 ∈ insert v2 τ.1 := this ▸ Finset.mem_insert_self v1 τ.1
    rcases Finset.mem_insert.mp hm with h | h
    · exact h
    · exact absurd h hv1
  by_cases hd0 : dim v0 = 0
  · -- the new vertex is a vertex of the edge `b`
    have hcard : (Finset.univ.filter (fun v => TransvCZAlmostGood.Joined v b)).card =
        ((Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
          (fun ρ => dim ρ = dim (carrier ρ))).card := by
      apply Finset.card_bij (fun v hv => insSD τ v (fun w hw => Or.inl
        ((Finset.mem_filter.mp hv).2.1.le.trans (above w hw (by have := noD w hw; omega)))))
      · intro v hv
        have hJv := (Finset.mem_filter.mp hv).2
        exact hfullins v _ (notin v (by have := hJv.2; omega)) hJv.1
      · intro v1 hv1 v2 hv2 he
        have hJv := (Finset.mem_filter.mp hv1).2
        exact inj v1 v2 _ _ (notin v1 (by have := hJv.2; omega)) he
      · intro ρ hρ
        obtain ⟨v, _, hvτ, hins, hdv, hvb⟩ := hshape ρ hρ
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb, by omega⟩, ?_⟩
        apply Subtype.ext
        rw [insSD_val, hins]
    rw [← hcard, hX.edge_two b (by omega)]
    exact even_two
  · -- the new vertex lies in the diamond between `a` and `b`
    obtain ⟨a, haρ, hda⟩ := full_attains hX ρ0 hf0'' (dim v0 - 1) (by rw [hcar0]; omega)
    have haτ : a ∈ τ.1 := memτ a haρ (by intro e; rw [e] at hda; omega)
    have below : ∀ w ∈ τ.1, dim w < dim v0 → w ≤ a := by
      intro w hw hdw
      rcases Nat.lt_or_ge (dim w) (dim a) with h | h
      · exact (lt_of_dim_lt hX τ.1 τ.2.2 hw haτ h).le
      · exact le_of_eq (dim_inj hX τ.1 τ.2.2 hw haτ (by omega))
    have hab : a < b := lt_of_dim_lt hX τ.1 τ.2.2 haτ hbτ (by omega)
    have hcard : (Finset.univ.filter (fun v => TransvCZAlmostGood.Joined a v ∧
          TransvCZAlmostGood.Joined v b)).card =
        ((Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
          (fun ρ => dim ρ = dim (carrier ρ))).card := by
      apply Finset.card_bij (fun v hv => insSD τ v (fun w hw => by
        have hJv := (Finset.mem_filter.mp hv).2
        have hne := noD w hw
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact Or.inr ((below w hw h).trans hJv.1.1.le)
        · exact Or.inl (hJv.2.1.le.trans (above w hw h))))
      · intro v hv
        have hJv := (Finset.mem_filter.mp hv).2
        exact hfullins v _ (notin v (by have := hJv.2.2; omega)) hJv.2.1
      · intro v1 hv1 v2 hv2 he
        have hJv := (Finset.mem_filter.mp hv1).2
        exact inj v1 v2 _ _ (notin v1 (by have := hJv.2.2; omega)) he
      · intro ρ hρ
        obtain ⟨v, hvρ, hvτ, hins, hdv, hvb⟩ := hshape ρ hρ
        have haρ' : a ∈ ρ.1 := by
          rw [hins]; exact Finset.mem_insert_of_mem haτ
        have hav : a < v := lt_of_dim_lt hX ρ.1 ρ.2.2 haρ' hvρ (by omega)
        refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hav, by omega⟩, ⟨hvb, by omega⟩⟩, ?_⟩
        apply Subtype.ext
        rw [insSD_val, hins]
    rw [← hcard]
    exact hX.diamond_even a b hab (by omega)

end A4Sd

open A4Sd in
theorem solution {X : Type} [PartialOrder X] [Fintype X] [CellPoset X]
    (hX : IsRegularCellPoset X) (K : Type) [Field K] [Fintype K] [CharP K 2] :
    bdry K ∘ₗ subdivMap K X = subdivMap K X ∘ₗ bdry K := by
  apply LinearMap.ext
  intro x
  funext τ
  simp only [LinearMap.comp_apply, bdry, subdivMap, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← Finset.sum_filter]
  by_cases hτ : dim τ = dim (carrier τ)
  · rw [if_pos hτ]
    have hτc : τ.1.card = dim (carrier τ) + 1 := (full_iff τ).mp hτ
    refine Finset.sum_bij' (fun ρ _ => carrier ρ)
      (fun σ hσ => insSD τ σ (fun w hw => Or.inr ((le_carrier τ hw).trans
        (Finset.mem_filter.mp hσ).2.1.le))) ?_ ?_ ?_ ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      obtain ⟨hlt, hd⟩ := caseA_lt hX τ ρ hτc hρ.1 hρ.2
      exact ⟨hlt, hd⟩
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      have hστ : σ ∉ τ.1 := fun h => lt_irrefl _ (lt_of_lt_of_le hσ'.1 (le_carrier τ h))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨joined_insSD τ σ _ hστ, ?_⟩
      have hc : carrier (insSD τ σ (fun w hw => Or.inr ((le_carrier τ hw).trans hσ'.1.le))) =
          σ := by
        apply carrier_eq _ (by rw [insSD_val]; exact Finset.mem_insert_self _ _)
        intro u hu
        rw [insSD_val] at hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · exact le_rfl
        · exact (le_carrier τ hu).trans hσ'.1.le
      rw [full_iff, hc, insSD_val, Finset.card_insert_of_notMem hστ, hτc, hσ'.2]
    · intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      obtain ⟨hlt, _⟩ := caseA_lt hX τ ρ hτc hρ.1 hρ.2
      have hJ' := (joined_iff τ ρ).mp hρ.1
      have hnot : carrier ρ ∉ τ.1 := fun h => lt_irrefl _ (lt_of_lt_of_le hlt (le_carrier τ h))
      apply Subtype.ext
      rw [insSD_val]
      exact (eq_insert hJ'.1.subset hJ'.2 (carrier_mem ρ) hnot).symm
    · intro σ hσ
      have hσ' := (Finset.mem_filter.mp hσ).2
      apply carrier_eq _ (by rw [insSD_val]; exact Finset.mem_insert_self _ _)
      intro u hu
      rw [insSD_val] at hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · exact le_rfl
      · exact (le_carrier τ hu).trans hσ'.1.le
    · intro ρ hρ; rfl
  · rw [if_neg hτ]
    have hτc : ¬ τ.1.card = dim (carrier τ) + 1 := fun h => hτ ((full_iff τ).mpr h)
    have hconst : ∀ ρ ∈ (Finset.univ.filter (fun ρ => TransvCZAlmostGood.Joined τ ρ)).filter
        (fun ρ => dim ρ = dim (carrier ρ)), x (carrier ρ) = x (carrier τ) := by
      intro ρ hρ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
      rw [caseB_car hX τ ρ hτc hρ.1 hρ.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    obtain ⟨k, hk⟩ := caseB_even hX τ hτc
    have h2 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
    rw [hk, Nat.cast_add, ← two_mul, h2, zero_mul, zero_mul]


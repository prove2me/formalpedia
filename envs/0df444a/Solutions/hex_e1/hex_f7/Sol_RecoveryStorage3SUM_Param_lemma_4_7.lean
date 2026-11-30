-- Prove2me | solution 1 for RecoveryStorage3SUM.Param.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T07:42:48.92077+00:00
-- url     : https://prove2.me/submissions/a1e95281-3e35-4010-bb2d-9b46b407bbba

import Mathlib
import Definitions.hex_d1.hex_46.Def_RecoveryStorage3SUM_Param
import Theorems.hex_f3.hex_e5.Thm_RecoveryStorage3SUM_Adaptive_isolation_prob

set_option autoImplicit false

namespace RS3_PB_lemma_4_7
open RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
open MeasureTheory

lemma u_mem_partPairs {X B : Finset ℤ} {ab : ℤ × ℤ} (h : ab ∈ partPairs X B) :
    ab.1 ∈ X ∧ ab.2 ∈ B := by
  unfold partPairs at h
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort] at h
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  exact ⟨ha, hb⟩

lemma u_part_subset {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at ha
  obtain ⟨x, _, rfl⟩ := ha
  exact x.2

lemma u_residue_lt (p : ℕ) (hp : 0 < p) (x : ℤ) : residue p x < p := by
  unfold residue
  have h0 : 0 ≤ x % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp.ne')
  have h1 : x % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp)
  omega

lemma u_mem_partPairs_iff {X B : Finset ℤ} (a b : ℤ) :
    (a, b) ∈ partPairs X B ↔ a ∈ X ∧ b ∈ B := by
  unfold partPairs
  simp only [List.mem_flatMap, List.mem_map, Finset.mem_sort, Prod.mk.injEq]
  constructor
  · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨ha', hb'⟩
  · rintro ⟨ha, hb⟩; exact ⟨a, ha, b, hb, rfl, rfl⟩

lemma u_length_partPairs (X B : Finset ℤ) : (partPairs X B).length = X.card * B.card := by
  unfold partPairs
  rw [List.length_flatMap]
  simp only [List.length_map, Finset.length_sort]
  rw [List.map_const', List.sum_replicate, Finset.length_sort, smul_eq_mul]

lemma u_disc {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ) (run : Attempt A K L)
    (inv : Fin K → Fin L → ℕ → Option ℕ) (c : ℤ) (hp : 0 < run.p)
    (hsize : ∀ k i, (part (run.π k) i).card * B.card ≤ 2 * run.p)
    (hinv : ∀ k i, CorrectInverter (2 * run.p) (paddedMap (part (run.π k) i) B R run.p) (inv k i))
    (hiso : ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (run.π k) i ∧
        ∀ ab' ∈ unmarkedClass A B R run.p (residue run.p c), ab'.1 ∈ part (run.π k) i → ab'.1 = ab.1) :
    ∀ ab ∈ unmarkedClass A B R run.p (residue run.p c),
      ab.1 ∈ discovered B R run inv (residue run.p c) := by
  classical
  set r := residue run.p c with hrdef
  have hr : r < run.p := u_residue_lt run.p hp c
  set M := unmarkedClass A B R run.p r with hMdef
  intro ab hab
  obtain ⟨k, i, hai, hisol⟩ := hiso ab hab
  have habM := hab
  simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product] at habM
  obtain ⟨⟨_, hbB⟩, hres, hunm⟩ := habM
  set X := part (run.π k) i with hX
  have hmemP : (ab.1, ab.2) ∈ partPairs X B := (u_mem_partPairs_iff _ _).2 ⟨hai, hbB⟩
  obtain ⟨x₀, hx₀, hget⟩ := List.getElem_of_mem hmemP
  have hx₀2 : x₀ < 2 * run.p := by
    have h1 := u_length_partPairs X B
    have h2 : X.card * B.card ≤ 2 * run.p := hsize k i
    omega
  have hG₀ : paddedMap X B R run.p x₀ = r := by
    unfold paddedMap
    rw [List.getElem?_eq_getElem hx₀, hget]
    simp [hunm, hres]
  have hI := hinv k i r (by omega)
  unfold InvertsAt at hI
  revert hI
  rcases hq : inv k i r with _ | x
  · intro hI; exact absurd hG₀ (hI x₀ hx₀2)
  · intro hI
    obtain ⟨_, hGx⟩ := hI
    have hcase : ∃ ab', (partPairs X B)[x]? = some ab' ∧ ab'.1 + ab'.2 ∉ markedSet R B ∧
        residue run.p (ab'.1 + ab'.2) = r := by
      unfold paddedMap at hGx
      revert hGx
      rcases hpp : (partPairs X B)[x]? with _ | ab'
      · intro h; simp only at h; omega
      · intro h
        simp only at h
        split_ifs at h with hm
        · omega
        · exact ⟨ab', rfl, hm, h⟩
    obtain ⟨ab', hpp, hm', hres'⟩ := hcase
    have hab'mem : ab' ∈ partPairs X B := List.mem_of_getElem? hpp
    obtain ⟨h1, h2⟩ := u_mem_partPairs hab'mem
    have hab'M : ab' ∈ M := by
      simp only [hMdef, unmarkedClass, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨u_part_subset _ _ h1, h2⟩, hres', hm'⟩
    have heq : ab'.1 = ab.1 := hisol ab' hab'M h1
    unfold discovered
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨k, i, ?_⟩
    rw [hq]
    simp only
    have hG' : paddedMap (part (run.π k) i) B R run.p x = r := hGx
    rw [if_pos hG']
    rw [show (partPairs (part (run.π k) i) B)[x]? = some ab' from hpp]
    simp [heq]

lemma u_padded_selfmap (X B R : Finset ℤ) (p : ℕ) (hp : 0 < p) :
    IsSelfMap (2 * p) (paddedMap X B R p) := by
  intro x _
  unfold paddedMap
  have h1 : x % p < p := Nat.mod_lt _ hp
  split
  · split_ifs
    all_goals first
      | omega
      | exact lt_of_lt_of_le (u_residue_lt p hp _) (by omega : p ≤ 2 * p)
  · omega

section CL
open Classical

lemma unifProb_nonneg {α : Type*} (S : Finset α) (E : α → Prop) : 0 ≤ unifProb S E := by
  unfold unifProb; positivity

lemma unifProb_mono {α : Type*} (S : Finset α) (E F : α → Prop) (h : ∀ x ∈ S, E x → F x) :
    unifProb S E ≤ unifProb S F := by
  unfold unifProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun x hx => by
    simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, h x hx.1 hx.2⟩)

lemma unifProb_sub {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ)
    (hT : (T.card : ℝ) ≤ c * S.card) (hS : S.Nonempty) : unifProb S E ≤ c * unifProb T E := by
  unfold unifProb
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hTpos : (0:ℝ) < T.card := by exact_mod_cast (hS.mono hST).card_pos
  have h1 : ((S.filter E).card : ℝ) ≤ (T.filter E).card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hST)
  have h0 : (0:ℝ) ≤ ((T.filter E).card : ℝ) / T.card := by positivity
  rw [div_le_iff₀ hSpos]
  calc ((S.filter E).card : ℝ) ≤ (T.filter E).card := h1
    _ = ((T.filter E).card / T.card) * T.card := by field_simp
    _ ≤ ((T.filter E).card / T.card) * (c * S.card) := mul_le_mul_of_nonneg_left hT h0
    _ = c * ((T.filter E).card / T.card) * S.card := by ring

lemma unifProb_sub' {α : Type*} (S T : Finset α) (hST : S ⊆ T) (E : α → Prop) (c : ℝ) (hc : 0 ≤ c)
    (hT : (T.card : ℝ) ≤ c * S.card) : unifProb S E ≤ c * unifProb T E := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    simp only [unifProb, Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg hc (unifProb_nonneg _ _)
  · exact unifProb_sub S T hST E c hT hS

lemma unifProb_false {α : Type*} (S : Finset α) (E : α → Prop) (h : ∀ x ∈ S, ¬ E x) :
    unifProb S E = 0 := by
  unfold unifProb
  rw [Finset.filter_eq_empty_iff.2 h]
  simp

lemma unifProb_prod_le {α β : Type*} (s : Finset α) (t : Finset β) (E : α → β → Prop) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a ∈ s, unifProb t (E a) ≤ ε) :
    unifProb (s ×ˢ t) (fun x => E x.1 x.2) ≤ ε := by
  rcases t.eq_empty_or_nonempty with ht | ht
  · subst ht; simp [unifProb, hε]
  have htpos : (0:ℝ) < t.card := by exact_mod_cast ht.card_pos
  have hcard : ((s ×ˢ t).filter fun x => E x.1 x.2).card = ∑ a ∈ s, (t.filter (E a)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hle : ∀ a ∈ s, ((t.filter (E a)).card : ℝ) ≤ ε * t.card := by
    intro a ha
    have := h a ha
    unfold unifProb at this
    rwa [div_le_iff₀ htpos] at this
  unfold unifProb
  rw [hcard, Finset.card_product]
  rcases s.eq_empty_or_nonempty with hs | hs
  · subst hs; simp [hε]
  have hspos : (0:ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [div_le_iff₀ (by positivity)]
  push_cast
  calc (∑ a ∈ s, ((t.filter (E a)).card : ℝ)) ≤ ∑ _a ∈ s, ε * t.card := Finset.sum_le_sum hle
    _ = ε * (s.card * t.card) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma unifAvg_le {α : Type*} (S : Finset α) (f : α → ℝ) (bad : α → Prop) (a : ℝ) (ha : 0 ≤ a)
    (h1 : ∀ x ∈ S, f x ≤ 1 + a) (h2 : ∀ x ∈ S, ¬ bad x → f x ≤ a) :
    unifAvg S f ≤ unifProb S bad + a := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS; simp [unifAvg, unifProb, ha]
  have hSpos : (0:ℝ) < S.card := by exact_mod_cast hS.card_pos
  unfold unifAvg unifProb
  rw [← Finset.sum_filter_add_sum_filter_not S bad f]
  have hA : ∑ x ∈ S.filter bad, f x ≤ (S.filter bad).card * (1 + a) := by
    have := Finset.sum_le_sum (s := S.filter bad) (g := fun _ => 1 + a)
      (fun x hx => h1 x (Finset.mem_filter.1 hx).1)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hB : ∑ x ∈ S.filter (fun x => ¬ bad x), f x ≤ (S.filter (fun x => ¬ bad x)).card * a := by
    have := Finset.sum_le_sum (s := S.filter (fun x => ¬ bad x)) (g := fun _ => a)
      (fun x hx => h2 x (Finset.mem_filter.1 hx).1 (Finset.mem_filter.1 hx).2)
    rw [Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hc := Finset.card_filter_add_card_filter_not (s := S) bad
  have hc' : ((S.filter bad).card : ℝ) + (S.filter (fun x => ¬ bad x)).card = S.card := by
    exact_mod_cast hc
  have hid : ((S.filter bad).card : ℝ) * (1 + a) + (S.filter (fun x => ¬ bad x)).card * a =
      (S.filter bad).card + a * S.card := by rw [← hc']; ring
  rw [div_le_iff₀ hSpos, add_mul, div_mul_cancel₀ _ hSpos.ne']
  linarith

lemma inv_union {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (build : ι → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η)
    (N : ι → ℕ) (f : ι → ℕ → ℕ) (hf : ∀ i, IsSelfMap (N i) (f i)) :
    μ.real {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤
      (Fintype.card ι : ℝ) * η := by
  have hset : {ω | ∃ i, ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} =
      ⋃ i, {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} := by
    ext ω; simp
  rw [hset]
  refine le_trans (measureReal_iUnion_fintype_le _) ?_
  have : ∀ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)} ≤ η := fun i =>
    ENNReal.toReal_le_of_le_ofReal hη (hlaw i (N i) (f i) (hf i))
  calc ∑ i, μ.real {ω | ¬ CorrectInverter (N i) (f i) (build i (N i) (f i) ω)}
        ≤ ∑ _i : ι, η := Finset.sum_le_sum fun i _ => this i
    _ = _ := by simp [Finset.sum_const, Finset.card_univ]

lemma run_inv_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {A : Finset ℤ} {K L : ℕ} (B R : Finset ℤ)
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hlaw : InverterLaw μ build η) (x : ℕ × (Fin K → A → Fin L)) (hp : 0 < x.1) :
    μ.real {ω | ¬ ∀ k i, CorrectInverter (2 * x.1) (paddedMap (part (x.2 k) i) B R x.1)
      (runInverters B R build (toRun x) ω k i)} ≤ (K : ℝ) * L * η := by
  have h := inv_union μ build η hη hlaw (fun _ => 2 * x.1)
    (fun ki => paddedMap (part (x.2 ki.1) ki.2) B R x.1)
    (fun _ => u_padded_selfmap _ _ _ _ hp)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  push Not at hω
  obtain ⟨k, i, hki⟩ := hω
  exact ⟨(k, i), hki⟩

noncomputable def Fset (A B R : Finset ℤ) (p : ℕ) (c : ℤ) : Finset A :=
  A.attach.filter fun a => ∃ b, (a.1, b) ∈ unmarkedClass A B R p (residue p c)

def Iso {K L : ℕ} (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (πs : Fin K → A → Fin L) : Prop :=
  ∀ a ∈ Fset A B R p c, ∃ k : Fin K, ∀ a' ∈ Fset A B R p c, a' ≠ a → πs k a' ≠ πs k a

lemma Fset_card (A B R : Finset ℤ) (p : ℕ) (c : ℤ) :
    (Fset A B R p c).card ≤ (unmarkedClass A B R p (residue p c)).card := by
  calc (Fset A B R p c).card = ((Fset A B R p c).map (Function.Embedding.subtype _)).card :=
        (Finset.card_map _).symm
    _ ≤ ((unmarkedClass A B R p (residue p c)).image Prod.fst).card := by
        apply Finset.card_le_card
        intro a ha
        simp only [Finset.mem_map, Fset, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coe_subtype] at ha
        obtain ⟨x, ⟨b, hb⟩, rfl⟩ := ha
        exact Finset.mem_image.2 ⟨(x.1, b), hb, rfl⟩
    _ ≤ _ := Finset.card_image_le

lemma iso_hiso (A B R : Finset ℤ) (p : ℕ) (c : ℤ) {K L : ℕ} (πs : Fin K → A → Fin L)
    (h : Iso A B R p c πs) :
    ∀ ab ∈ unmarkedClass A B R p (residue p c), ∃ (k : Fin K) (i : Fin L),
      ab.1 ∈ part (πs k) i ∧
        ∀ ab' ∈ unmarkedClass A B R p (residue p c), ab'.1 ∈ part (πs k) i → ab'.1 = ab.1 := by
  intro ab hab
  have haA : ab.1 ∈ A := by
    unfold unmarkedClass at hab
    simp only [Finset.mem_filter, Finset.mem_product] at hab
    exact hab.1.1
  set a : A := ⟨ab.1, haA⟩ with hadef
  have haF : a ∈ Fset A B R p c := by
    simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨ab.2, hab⟩
  obtain ⟨k, hk⟩ := h a haF
  refine ⟨k, πs k a, ?_, ?_⟩
  · unfold part
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
    exact ⟨a, rfl, rfl⟩
  · intro ab' hab' hpart
    unfold part at hpart
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hpart
    obtain ⟨x, hx, hxv⟩ := hpart
    have hxF : x ∈ Fset A B R p c := by
      simp only [Fset, Finset.mem_filter, Finset.mem_attach, true_and]
      exact ⟨ab'.2, by rw [hxv]; exact hab'⟩
    by_contra hne
    have hxa : x ≠ a := by
      intro hxa
      apply hne
      rw [← hxv, hxa]
    exact hk x hxF hxa hx

lemma iso_prob (A B R : Finset ℤ) (p : ℕ) (c : ℤ) (K L τ : ℕ) (hL : 1 ≤ L)
    (hM : (unmarkedClass A B R p (residue p c)).card ≤ 2 * τ) :
    unifProb (partitionsSpace A K L) (fun πs => ¬ Iso A B R p c πs) ≤
      2 * τ * ((2 * τ : ℝ) / L) ^ K := by
  have hF : ((Fset A B R p c).card : ℝ) ≤ 2 * τ := by
    have := le_trans (Fset_card A B R p c) hM
    exact_mod_cast this
  have hLpos : (0:ℝ) < L := by exact_mod_cast hL
  refine le_trans (unifProb_mono _ _ (fun πs => ∃ a ∈ Fset A B R p c, ∀ k : Fin K,
      ∃ a' ∈ Fset A B R p c, a' ≠ a ∧ πs k a' = πs k a) ?_) ?_
  · intro πs _ h
    unfold Iso at h
    push Not at h
    exact h
  refine le_trans (isolation_prob A K L (Fset A B R p c)) ?_
  have hq : ((Fset A B R p c).card : ℝ) / L ≤ (2 * τ : ℝ) / L :=
    div_le_div_of_nonneg_right hF hLpos.le
  have hq0 : 0 ≤ ((Fset A B R p c).card : ℝ) / L := by positivity
  exact mul_le_mul hF (pow_le_pow_left₀ hq0 hq K) (by positivity) (by positivity)

lemma att_iso (A B R : Finset ℤ) (c : ℤ) (Rp K L τ : ℕ) (hL : 1 ≤ L) :
    unifProb (attemptSpaceP A Rp K L) (fun x =>
      (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ ∧ ¬ Iso A B R x.1 c x.2) ≤
      2 * τ * ((2 * τ : ℝ) / L) ^ K := by
  unfold attemptSpaceP
  refine unifProb_prod_le _ _ (fun p πs =>
    (unmarkedClass A B R p (residue p c)).card ≤ 2 * τ ∧ ¬ Iso A B R p c πs) _
    (by positivity) (fun p _ => ?_)
  by_cases hs : (unmarkedClass A B R p (residue p c)).card ≤ 2 * τ
  · exact le_trans (unifProb_mono _ _ _ (fun πs _ h => h.2)) (iso_prob A B R p c K L τ hL hs)
  · rw [unifProb_false _ _ (fun πs _ h => hs h.1)]; positivity

lemma att_facts (A : Finset ℤ) (Rp K L : ℕ) (x : ℕ × (Fin K → A → Fin L))
    (hx : x ∈ attemptSpaceP A Rp K L) :
    Rp ≤ x.1 ∧ Nat.Prime x.1 ∧ ∀ k, IsBalanced (x.2 k) := by
  unfold attemptSpaceP primeSpaceP partitionsSpace balancedSpace at hx
  simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_Ico, Fintype.mem_piFinset,
    Finset.mem_univ, true_and] at hx
  exact ⟨hx.1.1.1, hx.1.2, hx.2⟩

theorem main (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ) (hL : 1 ≤ L)
    (hsize : B.card * ((A.card + L - 1) / L) ≤ 2 * Rp)
    (hS : ((attemptSpaceP A Rp K L).card : ℝ) ≤
      4 * ((((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)).card : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hbuild : InverterLaw μ build η) :
    unifAvg ((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)
        (fun x => μ.real {ω | ¬ ∀ ab ∈ unmarkedClass A B R x.1 (residue x.1 c),
          ab.1 ∈ discovered B R (toRun x) (runInverters B R build (toRun x) ω) (residue x.1 c)}) ≤
      4 * (2 * τ * ((2 * τ : ℝ) / L) ^ K) + K * L * η := by
  have hKL0 : (0:ℝ) ≤ (K : ℝ) * L * η := by positivity
  refine le_trans (unifAvg_le _ _ (fun x => ¬ Iso A B R x.1 c x.2) _ hKL0 ?_ ?_) ?_
  · intro x _
    have : μ.real {ω | ¬ ∀ ab ∈ unmarkedClass A B R x.1 (residue x.1 c),
        ab.1 ∈ discovered B R (toRun x) (runInverters B R build (toRun x) ω) (residue x.1 c)} ≤ 1 :=
      measureReal_le_one
    linarith
  · intro x hx hiso
    rw [not_not] at hiso
    have hxatt : x ∈ attemptSpaceP A Rp K L :=
      Finset.filter_subset _ _ ((Finset.filter_subset _ _) hx)
    obtain ⟨hpl, hprime, hbal⟩ := att_facts A Rp K L x hxatt
    have hp : 0 < x.1 := hprime.pos
    have hsz : ∀ k i, (part (x.2 k) i).card * B.card ≤ 2 * x.1 := by
      intro k i
      have h1 := (hbal k i).2
      calc (part (x.2 k) i).card * B.card ≤ (A.card + L - 1) / L * B.card :=
            Nat.mul_le_mul_right _ h1
        _ = B.card * ((A.card + L - 1) / L) := Nat.mul_comm _ _
        _ ≤ 2 * Rp := hsize
        _ ≤ 2 * x.1 := by omega
    refine le_trans (measureReal_mono ?_) (run_inv_bound μ B R build η hη hbuild x hp)
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    intro hall
    apply hω
    exact u_disc B R (toRun x) _ c hp hsz hall (iso_hiso A B R x.1 c x.2 hiso)
  · refine add_le_add ?_ le_rfl
    refine le_trans (unifProb_mono _ _ (fun x =>
      (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ ∧ ¬ Iso A B R x.1 c x.2) ?_) ?_
    · intro x hx h
      exact ⟨(Finset.mem_filter.1 hx).2, h⟩
    have hsubP : ((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ) ⊆ attemptSpaceP A Rp K L := by
      intro x hx
      have := (Finset.mem_filter.1 hx).1
      unfold passingAttemptsP at this
      exact (Finset.mem_filter.1 this).1
    refine le_trans (unifProb_sub' _ (attemptSpaceP A Rp K L) hsubP _ 4 (by norm_num) hS) ?_
    have hatt := att_iso A B R c Rp K L τ hL
    linarith

end CL

end RS3_PB_lemma_4_7

open Classical MeasureTheory RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param in
theorem solution (A B R : Finset ℤ) (c : ℤ) (τ Rp θ K L : ℕ) (hL : 1 ≤ L)
    (hsize : B.card * ((A.card + L - 1) / L) ≤ 2 * Rp)
    (hS : ((attemptSpaceP A Rp K L).card : ℝ) ≤
      4 * ((((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)).card : ℝ))
    {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (build : Fin K × Fin L → ℕ → (ℕ → ℕ) → Ω → ℕ → Option ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hbuild : InverterLaw μ build η) :
    unifAvg ((passingAttemptsP A B R Rp θ K L).filter fun x =>
          (unmarkedClass A B R x.1 (residue x.1 c)).card ≤ 2 * τ)
        (fun x => μ.real {ω | ¬ ∀ ab ∈ unmarkedClass A B R x.1 (residue x.1 c),
          ab.1 ∈ discovered B R (toRun x) (runInverters B R build (toRun x) ω) (residue x.1 c)}) ≤
      4 * (2 * τ * ((2 * τ : ℝ) / L) ^ K) + K * L * η :=
  RS3_PB_lemma_4_7.main A B R c τ Rp θ K L hL hsize hS μ build η hη hbuild

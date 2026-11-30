-- Prove2me | solution 1 for ProportionalGroupDivision.Main.theorem_10
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:38:14.650095+00:00
-- url     : https://prove2.me/submissions/8d53b3c8-d6d0-4b94-a990-cf289858b8dc

import Theorems.hex_a5.hex_51.Thm_ProportionalGroupDivision_Main_claim_11
import Theorems.hex_42.hex_06.Thm_ProportionalGroupDivision_Main_claim_12
import Theorems.hex_a1.hex_10.Thm_ProportionalGroupDivision_Main_claim_13
import Mathlib
import Definitions.hex_2a.hex_b2.Def_ProportionalGroupDivision_Main_Structured
import Definitions.hex_7c.hex_1d.Def_ProportionalGroupDivision_Main_Gifting

open scoped BigOperators
open Classical

namespace ProportionalGroupDivision.Main.GiftAux
open ProportionalGroupDivision.Main

variable {ns m : ℕ}

lemma colSum_nonneg (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    (S : Finset (Fin ns)) (j : Fin m) : 0 ≤ colSum A S j :=
  Finset.sum_nonneg (fun i _ => (hA i j).1)

lemma colSum_le_card (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    (S : Finset (Fin ns)) (j : Fin m) : colSum A S j ≤ S.card := by
  unfold colSum
  calc ∑ i ∈ S, A i j ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun i _ => (hA i j).2)
    _ = S.card := by simp

lemma colSum_mono (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    {S S' : Finset (Fin ns)} (h : S' ⊆ S) (j : Fin m) : colSum A S' j ≤ colSum A S j :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hA i j).1)

lemma colSum_le_lam (A : Matrix (Fin ns) (Fin m) ℝ) (S : Finset (Fin ns)) (v : Finset (Fin m))
    {j : Fin m} (hj : j ∉ v) : colSum A S j ≤ giftLam A S v := by
  unfold giftLam
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.2 ⟨j, by simp [hj], rfl⟩

lemma lam_nonneg (A : Matrix (Fin ns) (Fin m) ℝ) (S : Finset (Fin ns)) (v : Finset (Fin m)) :
    0 ≤ giftLam A S v := by
  unfold giftLam
  exact Finset.le_max' _ _ (Finset.mem_insert_self _ _)

lemma lam_le_card (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    (S : Finset (Fin ns)) (v : Finset (Fin m)) : giftLam A S v ≤ S.card := by
  unfold giftLam
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · positivity
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact colSum_le_card A hA S j

lemma lam_mono (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    {S S' : Finset (Fin ns)} {v v' : Finset (Fin m)} (hS : S' ⊆ S) (hv : v ⊆ v') :
    giftLam A S' v' ≤ giftLam A S v := by
  conv_lhs => unfold giftLam
  apply Finset.max'_le
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact lam_nonneg A S v
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
    have hj' : j ∉ v' := by simpa using hj
    exact (colSum_mono A hA hS j).trans (colSum_le_lam A S v (fun h => hj' (hv h)))

lemma lam_attained (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1)
    (S : Finset (Fin ns)) (v : Finset (Fin m)) {j0 : Fin m} (hj0 : j0 ∉ v) :
    ∃ j, j ∉ v ∧ colSum A S j = giftLam A S v := by
  have hmem := Finset.max'_mem (insert 0 ((Finset.univ.filter (fun j => j ∉ v)).image (colSum A S)))
    (Finset.insert_nonempty _ _)
  change giftLam A S v ∈ _ at hmem
  rcases Finset.mem_insert.1 hmem with h0 | h
  · refine ⟨j0, hj0, le_antisymm ?_ ?_⟩
    · rw [h0]; exact (colSum_le_lam A S v hj0).trans (le_of_eq h0)
    · rw [h0]; exact colSum_nonneg A hA S j0
  · obtain ⟨j, hj, hj2⟩ := Finset.mem_image.1 h
    exact ⟨j, by simpa using hj, hj2⟩

lemma choice_some {τ : TieOrder ns m} {A : Matrix (Fin ns) (Fin m) ℝ} {S : Finset (Fin ns)}
    {v : Finset (Fin m)} {j : Fin m} (h : giftChoice τ A S v = some j) :
    j ∉ v ∧ colSum A S j = giftLam A S v := by
  unfold giftChoice at h
  have := List.find?_some h
  simpa using this

lemma choice_none {τ : TieOrder ns m} {A : Matrix (Fin ns) (Fin m) ℝ}
    (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) {S : Finset (Fin ns)}
    {v : Finset (Fin m)} (h : giftChoice τ A S v = none) : ∀ j, j ∈ v := by
  intro j0
  by_contra hj0
  obtain ⟨j, hjv, hj⟩ := lam_attained A hA S v hj0
  unfold giftChoice at h
  rw [List.find?_eq_none] at h
  have hmem : j ∈ (List.finRange m).map τ.goods := by
    rw [List.mem_map]
    exact ⟨τ.goods.symm j, List.mem_finRange _, by simp⟩
  exact h j hmem (by simp [hjv, hj])

noncomputable def remList (τ : TieOrder ns m) (θ : ℝ) (A : Matrix (Fin ns) (Fin m) ℝ)
    (st : GiftState ns m) : List (Fin ns) :=
  ((List.finRange ns).map τ.agents).filter
      (fun i => decide (i ∈ st.active ∧ θ * Real.sqrt (giftLam A st.active st.gifted) ≤
        ∑ g ∈ st.gifted, A i g))

lemma step_eq (τ : TieOrder ns m) (θ s : ℝ) (A : Matrix (Fin ns) (Fin m) ℝ) (st : GiftState ns m) :
    giftStep τ θ s A st =
      if st.done then st else
      if remList τ θ A st ≠ [] then
        { st with active := st.active \ (remList τ θ A st).toFinset,
                  removals := st.removals ++ (remList τ θ A st).map
                    (fun i => (i, giftLam A st.active st.gifted)) }
      else if giftLam A st.active st.gifted < s ∨ st.active = ∅ then { st with done := true }
      else match giftChoice τ A st.active st.gifted with
        | none => { st with done := true }
        | some j => { st with gifted := insert j st.gifted } := rfl

lemma mem_remList {τ : TieOrder ns m} {θ : ℝ} {A : Matrix (Fin ns) (Fin m) ℝ}
    {st : GiftState ns m} {i : Fin ns} :
    i ∈ remList τ θ A st ↔ i ∈ st.active ∧ θ * Real.sqrt (giftLam A st.active st.gifted) ≤
        ∑ g ∈ st.gifted, A i g := by
  unfold remList
  rw [List.mem_filter]
  constructor
  · rintro ⟨-, h⟩; simpa using h
  · intro h
    refine ⟨?_, by simpa using h⟩
    rw [List.mem_map]
    exact ⟨τ.agents.symm i, List.mem_finRange _, by simp⟩

lemma remList_nodup (τ : TieOrder ns m) (θ : ℝ) (A : Matrix (Fin ns) (Fin m) ℝ)
    (st : GiftState ns m) : (remList τ θ A st).Nodup := by
  unfold remList
  apply List.Nodup.filter
  exact (List.nodup_finRange ns).map τ.agents.injective

noncomputable def Tset (st : GiftState ns m) (ℓ : ℕ) : Finset (Fin ns) :=
  ((st.removals.drop ℓ).map Prod.fst).toFinset ∪ st.active

structure Inv (θ s : ℝ) (A : Matrix (Fin ns) (Fin m) ℝ) (st : GiftState ns m) : Prop where
  act : ∀ i, i ∈ st.active ↔ i ∉ st.removals.map Prod.fst
  nodup : (st.removals.map Prod.fst).Nodup
  snap : ∀ ℓ (h : ℓ < st.removals.length) (g : Fin m), g ∉ st.gifted →
    ∑ a ∈ Tset st ℓ, A a g ≤ (st.removals[ℓ]'h).2
  mono : st.removals.Pairwise (fun a b => b.2 ≤ a.2)
  lamle : ∀ e ∈ st.removals, giftLam A st.active st.gifted ≤ e.2
  bnd : ∀ e ∈ st.removals, e.2 ≤ ns
  c13 : ∀ e ∈ st.removals, θ * Real.sqrt e.2 ≤ ∑ g ∈ st.gifted, A e.1 g
  c11 : ∃ (G : Fin ns → ℝ) (L : ℝ), (∀ i, 0 ≤ G i) ∧ (st.gifted.card : ℝ) = ∑ i, G i ∧
          (∀ i ∈ st.active, G i * L ≤ ∑ g ∈ st.gifted, A i g) ∧
          giftLam A st.active st.gifted ≤ L ∧ (∀ i, G i ≤ (θ + 1) / Real.sqrt s)
  fin : st.done = true → st.active = ∅ ∨ giftLam A st.active st.gifted < s ∨ ∀ g, g ∈ st.gifted

lemma inv_init (θ s : ℝ) (hθ : 0 ≤ θ) (hs : 0 < s) (A : Matrix (Fin ns) (Fin m) ℝ) :
    Inv θ s A (giftInit ns m) where
  act := by intro i; simp [giftInit]
  nodup := by simp [giftInit]
  snap := by intro ℓ h; simp [giftInit] at h
  mono := by simp [giftInit]
  lamle := by simp [giftInit]
  bnd := by simp [giftInit]
  c13 := by simp [giftInit]
  c11 := ⟨fun _ => 0, giftLam A (giftInit ns m).active (giftInit ns m).gifted,
    fun _ => le_rfl, by simp [giftInit], by simp [giftInit], le_rfl,
    fun _ => by positivity⟩
  fin := by simp [giftInit]

lemma frac_le_inv_sqrt {a l : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hal : a ≤ l) (hl : 0 < l) :
    a / l ≤ 1 / Real.sqrt l := by
  have hsq : 0 < Real.sqrt l := Real.sqrt_pos.2 hl
  rw [div_le_div_iff₀ hl hsq, one_mul]
  have : a ≤ Real.sqrt l := by
    rcases le_or_gt l 1 with h1 | h1
    · exact hal.trans (Real.le_sqrt_of_sq_le (by nlinarith))
    · exact ha1.trans (by rw [Real.one_le_sqrt]; linarith)
  calc a * Real.sqrt l ≤ Real.sqrt l * Real.sqrt l := by
        exact mul_le_mul_of_nonneg_right this hsq.le
    _ = l := Real.mul_self_sqrt hl.le

section steps
variable {τ : TieOrder ns m} {θ s : ℝ} {A : Matrix (Fin ns) (Fin m) ℝ}

lemma card_le_ns (S : Finset (Fin ns)) : (S.card : ℝ) ≤ ns := by
  have := Finset.card_le_univ S
  simp only [Fintype.card_fin] at this
  exact_mod_cast this

lemma inv_remove (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) {st : GiftState ns m} (hI : Inv θ s A st)
    (hd : st.done = false) :
    Inv θ s A ({ st with
      active := st.active \ (remList τ θ A st).toFinset,
      removals := st.removals ++ (remList τ θ A st).map
        (fun i => (i, giftLam A st.active st.gifted)) } : GiftState ns m) := by
  set R := remList τ θ A st with hRdef
  set lam := giftLam A st.active st.gifted with hlam
  have hRact : ∀ i ∈ R, i ∈ st.active := fun i hi => (mem_remList.1 hi).1
  have hmapR : (R.map (fun i => (i, lam))).map Prod.fst = R := by
    rw [List.map_map]; exact List.map_id' _ |>.trans rfl
  have hlam' : giftLam A (st.active \ R.toFinset) st.gifted ≤ lam :=
    lam_mono A hA Finset.sdiff_subset (le_refl _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [List.map_append, hmapR, List.mem_append, Finset.mem_sdiff, List.mem_toFinset,
      not_or]
    rw [hI.act i]
  · simp only [List.map_append, hmapR]
    rw [List.nodup_append]
    refine ⟨hI.nodup, remList_nodup _ _ _ _, ?_⟩
    intro a ha b hb hab
    subst hab
    exact (hI.act a).1 (hRact a hb) ha
  · intro ℓ h g hg
    simp only [List.length_append, List.length_map] at h
    by_cases hℓ : ℓ < st.removals.length
    · simp only [List.getElem_append_left hℓ]
      refine le_trans ?_ (hI.snap ℓ hℓ g hg)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hA i g).1)
      intro x hx
      simp only [Tset, Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff] at hx ⊢
      rw [List.drop_append_of_le_length hℓ.le, List.map_append, hmapR, List.mem_append] at hx
      rcases hx with (hx | hx) | hx
      · exact Or.inl hx
      · exact Or.inr (hRact x hx)
      · exact Or.inr hx.1
    · push Not at hℓ
      rw [List.getElem_append_right hℓ]
      simp only [List.getElem_map]
      refine le_trans ?_ (colSum_le_lam A st.active st.gifted hg)
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hA i g).1)
      intro x hx
      simp only [Tset, Finset.mem_union, List.mem_toFinset, Finset.mem_sdiff] at hx
      rcases hx with hx | hx
      · rw [List.drop_append, List.drop_eq_nil_of_le hℓ, List.nil_append,
          List.map_drop, hmapR] at hx
        exact hRact x (List.mem_of_mem_drop hx)
      · exact hx.1
  · simp only
    rw [List.pairwise_append]
    refine ⟨hI.mono, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun _ => le_refl _) (List.pairwise_of_forall (fun _ _ => trivial))
    · intro a ha b hb
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      exact hI.lamle a ha
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact hlam'.trans (hI.lamle e he)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact hlam'
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact hI.bnd e he
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 he
      exact (lam_le_card A hA _ _).trans (card_le_ns _)
  · intro e he
    simp only [List.mem_append] at he
    rcases he with he | he
    · exact hI.c13 e he
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
      exact (mem_remList.1 hi).2
  · obtain ⟨G, L, h0, hcard, hact, hL, hb⟩ := hI.c11
    exact ⟨G, L, h0, hcard, fun i hi => hact i (Finset.mem_sdiff.1 hi).1, hlam'.trans hL, hb⟩
  · intro h; simp [hd] at h

lemma inv_done {st : GiftState ns m} (hI : Inv θ s A st)
    (hf : st.active = ∅ ∨ giftLam A st.active st.gifted < s ∨ ∀ g, g ∈ st.gifted) :
    Inv θ s A ({ st with done := true } : GiftState ns m) :=
  ⟨hI.act, hI.nodup, hI.snap, hI.mono, hI.lamle, hI.bnd, hI.c13, hI.c11, fun _ => hf⟩

lemma inv_gift (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s)
    {st : GiftState ns m} (hI : Inv θ s A st) (hd : st.done = false)
    (hR : remList τ θ A st = []) (hlam : s ≤ giftLam A st.active st.gifted) {j : Fin m}
    (hj : giftChoice τ A st.active st.gifted = some j) :
    Inv θ s A ({ st with gifted := insert j st.gifted } : GiftState ns m) := by
  obtain ⟨hjv, hcol⟩ := choice_some hj
  set lam := giftLam A st.active st.gifted with hlamdef
  have hlpos : 0 < lam := lt_of_lt_of_le hs hlam
  have hfilt : ∀ i ∈ st.active, ∑ g ∈ st.gifted, A i g < θ * Real.sqrt lam := by
    intro i hi
    by_contra hc
    push Not at hc
    have : i ∈ remList τ θ A st := mem_remList.2 ⟨hi, hc⟩
    rw [hR] at this; simp at this
  have hlam' : giftLam A st.active (insert j st.gifted) ≤ lam :=
    lam_mono A hA (le_refl _) (Finset.subset_insert _ _)
  have hsumins : ∀ i, ∑ g ∈ insert j st.gifted, A i g = ∑ g ∈ st.gifted, A i g + A i j := by
    intro i; rw [Finset.sum_insert hjv, add_comm]
  refine ⟨hI.act, hI.nodup, ?_, hI.mono, ?_, hI.bnd, ?_, ?_, ?_⟩
  · intro ℓ h g hg
    exact hI.snap ℓ h g (fun h' => hg (Finset.mem_insert_of_mem h'))
  · intro e he; exact hlam'.trans (hI.lamle e he)
  · intro e he
    refine (hI.c13 e he).trans ?_
    simp only
    rw [hsumins]; linarith [(hA e.1 j).1]
  · obtain ⟨G, L, h0, hcard, hact, hL, hb⟩ := hI.c11
    refine ⟨fun i => if i ∈ st.active then G i + A i j / lam else G i, lam, ?_, ?_, ?_, hlam', ?_⟩
    · intro i; dsimp only; split_ifs
      · exact add_nonneg (h0 i) (div_nonneg (hA i j).1 hlpos.le)
      · exact h0 i
    · simp only
      rw [Finset.card_insert_of_notMem hjv]
      push_cast
      rw [hcard]
      have : ∑ i, (if i ∈ st.active then G i + A i j / lam else G i) =
          ∑ i, G i + ∑ i ∈ st.active, A i j / lam := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ st.active)]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ st.active) G]
        have e1 : ∑ x ∈ Finset.univ.filter (fun i => i ∈ st.active),
            (if x ∈ st.active then G x + A x j / lam else G x) =
            ∑ x ∈ Finset.univ.filter (fun i => i ∈ st.active), (G x + A x j / lam) :=
          Finset.sum_congr rfl (fun x hx => by rw [if_pos (Finset.mem_filter.1 hx).2])
        have e2 : ∑ x ∈ Finset.univ.filter (fun i => ¬ i ∈ st.active),
            (if x ∈ st.active then G x + A x j / lam else G x) =
            ∑ x ∈ Finset.univ.filter (fun i => ¬ i ∈ st.active), G x :=
          Finset.sum_congr rfl (fun x hx => by rw [if_neg (Finset.mem_filter.1 hx).2])
        rw [e1, e2, Finset.sum_add_distrib]
        have : Finset.univ.filter (fun i => i ∈ st.active) = st.active := by ext; simp
        rw [this]; ring
      rw [this, ← Finset.sum_div]
      have : ∑ i ∈ st.active, A i j = lam := hcol
      rw [this, div_self hlpos.ne']
    · intro i hi
      simp only [if_pos hi]
      rw [hsumins]
      have h1 : G i * lam ≤ G i * L := mul_le_mul_of_nonneg_left (hL) (h0 i)
      have h2 := hact i hi
      rw [add_mul, div_mul_cancel₀ _ hlpos.ne']
      linarith
    · intro i
      dsimp only
      split_ifs with hi
      · have hGi : G i ≤ (∑ g ∈ st.gifted, A i g) / lam := by
          rw [le_div_iff₀ hlpos]
          exact (mul_le_mul_of_nonneg_left hL (h0 i)).trans (hact i hi)
        have hAij : A i j ≤ lam := by
          rw [← hcol]
          exact Finset.single_le_sum (f := fun i => A i j) (fun x _ => (hA x j).1) hi
        have hsq : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlpos
        have h3 : (∑ g ∈ st.gifted, A i g) / lam ≤ θ / Real.sqrt lam := by
          rw [div_le_div_iff₀ hlpos hsq]
          have := hfilt i hi
          calc (∑ g ∈ st.gifted, A i g) * Real.sqrt lam ≤ θ * Real.sqrt lam * Real.sqrt lam := by
                exact mul_le_mul_of_nonneg_right this.le hsq.le
            _ = θ * lam := by rw [mul_assoc, Real.mul_self_sqrt hlpos.le]
        have h4 := frac_le_inv_sqrt (hA i j).1 (hA i j).2 hAij hlpos
        have h5 : (θ + 1) / Real.sqrt lam ≤ (θ + 1) / Real.sqrt s := by
          apply div_le_div_of_nonneg_left (by linarith) (Real.sqrt_pos.2 hs)
          exact Real.sqrt_le_sqrt hlam
        calc G i + A i j / lam ≤ θ / Real.sqrt lam + 1 / Real.sqrt lam := by linarith
          _ = (θ + 1) / Real.sqrt lam := by ring
          _ ≤ _ := h5
      · exact hb i
  · intro h; simp [hd] at h

lemma inv_step (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s)
    {st : GiftState ns m} (hI : Inv θ s A st) : Inv θ s A (giftStep τ θ s A st) := by
  rw [step_eq]
  by_cases hd : st.done
  · rw [if_pos hd]; exact hI
  have hd' : st.done = false := by simpa using hd
  rw [if_neg hd]
  by_cases hR : remList τ θ A st ≠ []
  · rw [if_pos hR]; exact inv_remove hA hI hd'
  rw [if_neg hR]
  push Not at hR
  by_cases hc : giftLam A st.active st.gifted < s ∨ st.active = ∅
  · rw [if_pos hc]; exact inv_done hI (by tauto)
  rw [if_neg hc]
  push Not at hc
  cases hch : giftChoice τ A st.active st.gifted with
  | none => exact inv_done hI (Or.inr (Or.inr (choice_none hA hch)))
  | some j => exact inv_gift hA hθ hs hI hd' hR hc.1 hch

noncomputable def meas (st : GiftState ns m) : ℕ :=
  st.active.card + (Finset.univ.filter (fun g => g ∉ st.gifted)).card + (if st.done then 0 else 1)

lemma step_of_done {st : GiftState ns m} (hd : st.done = true) : giftStep τ θ s A st = st := by
  rw [step_eq, if_pos hd]

lemma meas_lt (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) {st : GiftState ns m} (hd : st.done = false) :
    meas (giftStep τ θ s A st) < meas st := by
  rw [step_eq, if_neg (by simp [hd])]
  by_cases hR : remList τ θ A st ≠ []
  · rw [if_pos hR]
    unfold meas
    simp only
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hR
    have hiA : i ∈ st.active := (mem_remList.1 hi).1
    have : (st.active \ (remList τ θ A st).toFinset).card < st.active.card := by
      apply Finset.card_lt_card
      refine ⟨Finset.sdiff_subset, fun h => ?_⟩
      have := h hiA
      simp [Finset.mem_sdiff, List.mem_toFinset, hi] at this
    omega
  rw [if_neg hR]
  by_cases hc : giftLam A st.active st.gifted < s ∨ st.active = ∅
  · rw [if_pos hc]; unfold meas; simp [hd]
  rw [if_neg hc]
  cases hch : giftChoice τ A st.active st.gifted with
  | none => unfold meas; simp [hd]
  | some j =>
    obtain ⟨hjv, -⟩ := choice_some hch
    unfold meas
    simp only
    have : (Finset.univ.filter (fun g => g ∉ insert j st.gifted)).card <
        (Finset.univ.filter (fun g => g ∉ st.gifted)).card := by
      apply Finset.card_lt_card
      refine ⟨fun x hx => ?_, fun h => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_insert, not_or] at hx ⊢
        exact ⟨hx.1, hx.2.2⟩
      · have := h (show j ∈ Finset.univ.filter (fun g => g ∉ st.gifted) by simp [hjv])
        simp at this
    omega

lemma iter_done_mono {st : GiftState ns m} (t : ℕ) (hd : ((giftStep τ θ s A)^[t] st).done = true) :
    ((giftStep τ θ s A)^[t + 1] st).done = true := by
  rw [Function.iterate_succ_apply', step_of_done hd]; exact hd

lemma meas_iter (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (st : GiftState ns m) :
    ∀ t, ((giftStep τ θ s A)^[t] st).done = false → meas ((giftStep τ θ s A)^[t] st) + t ≤ meas st
  | 0, _ => by simp
  | t + 1, h => by
    have hprev : ((giftStep τ θ s A)^[t] st).done = false := by
      by_contra hc
      have := iter_done_mono (τ := τ) (θ := θ) (s := s) (A := A) t (by simpa using hc)
      rw [this] at h; exact absurd h (by simp)
    have h1 := meas_iter hA st t hprev
    have h2 := meas_lt (τ := τ) (θ := θ) (s := s) hA hprev
    rw [Function.iterate_succ_apply']
    omega

lemma run_done (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) : (giftRun τ θ s A).done = true := by
  by_contra h
  have h' : (giftRun τ θ s A).done = false := by simpa using h
  have := meas_iter (τ := τ) (θ := θ) (s := s) hA (giftInit ns m) (ns + m + 1) h'
  have hm : meas (giftInit ns m) = ns + m + 1 := by
    simp [meas, giftInit]
  have hpos : 1 ≤ meas (giftRun τ θ s A) := by
    unfold meas; simp [h']
  unfold giftRun at hpos
  omega

lemma inv_iter (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) :
    ∀ t, Inv θ s A ((giftStep τ θ s A)^[t] (giftInit ns m))
  | 0 => inv_init θ s hθ hs A
  | t + 1 => by
    rw [Function.iterate_succ_apply']
    exact inv_step hA hθ hs (inv_iter hA hθ hs t)

lemma inv_run (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) :
    Inv θ s A (giftRun τ θ s A) := inv_iter hA hθ hs _

lemma delta_none {i : Fin ns}
    (h : ∀ e ∈ (giftRun τ θ s A).removals, e.1 ≠ i) : giftDelta τ θ s A i = s := by
  unfold giftDelta
  have : (giftRun τ θ s A).removals.find? (fun e => decide (e.1 = i)) = none := by
    rw [List.find?_eq_none]
    intro x hx; simpa using h x hx
  rw [this]

lemma delta_some (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) {e : Fin ns × ℝ}
    (he : e ∈ (giftRun τ θ s A).removals) : giftDelta τ θ s A e.1 = max e.2 s := by
  unfold giftDelta
  cases h : (giftRun τ θ s A).removals.find? (fun x => decide (x.1 = e.1)) with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd (by simp) (h e he)
  | some e' =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : e'.1 = e.1 := by simpa using List.find?_some h
    have : e' = e := List.inj_on_of_nodup_map hnd h1 he h2
    rw [this]

lemma delta_ge (i : Fin ns) : s ≤ giftDelta τ θ s A i := by
  unfold giftDelta
  cases (giftRun τ θ s A).removals.find? (fun e => decide (e.1 = i)) with
  | none => exact le_rfl
  | some e => exact le_max_right _ _

theorem claim13_gen (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) (i : Fin ns) :
    θ * Real.sqrt (giftDelta τ θ s A i) ≤
      max (∑ g ∈ giftedSet τ θ s A, A i g) (θ * Real.sqrt s) := by
  have hI := inv_run (τ := τ) hA hθ hs
  unfold giftDelta
  cases h : (giftRun τ θ s A).removals.find? (fun e => decide (e.1 = i)) with
  | none => exact le_max_right _ _
  | some e =>
    have h1 := List.mem_of_find?_eq_some h
    have h2 : e.1 = i := by simpa using List.find?_some h
    have hc := hI.c13 e h1
    rw [h2] at hc
    simp only
    rcases le_total e.2 s with hle | hle
    · rw [max_eq_right hle]; exact le_max_right _ _
    · rw [max_eq_left hle]; exact hc.trans (le_max_left _ _)

theorem claim11_gen (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) :
    ((giftedSet τ θ s A).card : ℝ) ≤ ns * ((θ + 1) / Real.sqrt s) := by
  have hI := inv_run (τ := τ) hA hθ hs
  obtain ⟨G, L, -, hcard, -, -, hb⟩ := hI.c11
  unfold giftedSet
  rw [hcard]
  calc ∑ i, G i ≤ ∑ _i : Fin ns, (θ + 1) / Real.sqrt s := Finset.sum_le_sum (fun i _ => hb i)
    _ = ns * ((θ + 1) / Real.sqrt s) := by simp

lemma order_nodup (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) :
    (giftOrder τ θ s A).Nodup := by
  unfold giftOrder
  simp only
  rw [List.nodup_append]
  refine ⟨hnd, ?_, ?_⟩
  · exact ((List.nodup_finRange ns).map τ.agents.injective).filter _
  · intro a ha b hb hab
    subst hab
    have := (List.mem_filter.1 hb).2
    simp [ha] at this

lemma mem_order (x : Fin ns) : x ∈ giftOrder τ θ s A := by
  unfold giftOrder
  simp only [List.mem_append]
  by_cases hx : x ∈ (giftRun τ θ s A).removals.map Prod.fst
  · exact Or.inl hx
  · right
    rw [List.mem_filter]
    refine ⟨?_, by simpa using hx⟩
    rw [List.mem_map]
    exact ⟨τ.agents.symm x, List.mem_finRange _, by simp⟩

lemma order_length (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) :
    (giftOrder τ θ s A).length = ns := by
  have h1 := List.toFinset_card_of_nodup (order_nodup (τ := τ) (θ := θ) (s := s) (A := A) hnd)
  have h2 : (giftOrder τ θ s A).toFinset = Finset.univ := by
    ext x; simp [mem_order]
  rw [h2, Finset.card_univ, Fintype.card_fin] at h1
  exact h1.symm

lemma perm_eq (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) (ℓ : Fin ns) :
    giftPerm τ θ s A ℓ = (giftOrder τ θ s A)[ℓ.val]'(by rw [order_length hnd]; exact ℓ.isLt) := by
  unfold giftPerm
  rw [List.getD_eq_getElem]

lemma perm_injective (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) :
    Function.Injective (giftPerm τ θ s A) := by
  intro a b hab
  rw [perm_eq hnd, perm_eq hnd] at hab
  exact Fin.ext ((order_nodup hnd).getElem_inj_iff.1 hab)

lemma perm_lt (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) (ℓ : Fin ns)
    (h : ℓ.val < (giftRun τ θ s A).removals.length) :
    giftPerm τ θ s A ℓ = ((giftRun τ θ s A).removals[ℓ.val]'h).1 := by
  rw [perm_eq hnd]
  unfold giftOrder
  simp only
  rw [List.getElem_append_left (by simpa using h)]
  simp

lemma perm_ge (hnd : ((giftRun τ θ s A).removals.map Prod.fst).Nodup) (ℓ : Fin ns)
    (h : (giftRun τ θ s A).removals.length ≤ ℓ.val) :
    giftPerm τ θ s A ℓ ∉ (giftRun τ θ s A).removals.map Prod.fst := by
  rw [perm_eq hnd]
  have hmem := List.getElem_mem (l := giftOrder τ θ s A) (n := ℓ.val)
    (by rw [order_length hnd]; exact ℓ.isLt)
  unfold giftOrder at hmem ⊢
  simp only at hmem ⊢
  rw [List.getElem_append_right (by simpa using h)]
  have := List.getElem_mem (l := ((List.finRange ns).map τ.agents).filter
      (fun i => decide (i ∉ (giftRun τ θ s A).removals.map Prod.fst)))
    (n := ℓ.val - ((giftRun τ θ s A).removals.map Prod.fst).length)
    (by
      have hl := order_length (τ := τ) (θ := θ) (s := s) (A := A) hnd
      unfold giftOrder at hl
      simp only [List.length_append] at hl
      have := ℓ.isLt
      simp only [List.length_map] at hl ⊢
      omega)
  have := (List.mem_filter.1 this).2
  simpa using this

theorem claim12_gen (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) :
    IsStructured (giftResidual τ θ s A)
      (fun ℓ => giftDelta τ θ s A (giftPerm τ θ s A ℓ)) := by
  have hI := inv_run (τ := τ) hA hθ hs
  have hnd := hI.nodup
  have hdone := run_done (τ := τ) (θ := θ) (s := s) hA
  set FS := giftRun τ θ s A with hFS
  have hDlt : ∀ (ℓ : Fin ns) (h : ℓ.val < FS.removals.length),
      giftDelta τ θ s A (giftPerm τ θ s A ℓ) = max (FS.removals[ℓ.val]'h).2 s := by
    intro ℓ h
    rw [perm_lt hnd ℓ h]
    exact delta_some hnd (List.getElem_mem h)
  have hDge : ∀ (ℓ : Fin ns), FS.removals.length ≤ ℓ.val →
      giftDelta τ θ s A (giftPerm τ θ s A ℓ) = s := by
    intro ℓ h
    apply delta_none
    intro e he hei
    exact perm_ge hnd ℓ h (List.mem_map.2 ⟨e, he, hei⟩)
  refine ⟨fun ℓ => lt_of_lt_of_le hs (delta_ge _), ?_, fun ℓ g => hA _ _, ?_⟩
  · intro a b hab
    by_cases hb : b.val < FS.removals.length
    · have ha : a.val < FS.removals.length := lt_of_le_of_lt hab hb
      simp only
      rw [hDlt a ha, hDlt b hb]
      apply max_le_max_right
      rcases lt_or_eq_of_le (show a.val ≤ b.val from hab) with hlt | heq
      · exact List.pairwise_iff_getElem.1 hI.mono a.val b.val ha hb hlt
      · simp [heq]
    · push Not at hb
      simp only
      rw [hDge b hb]
      exact delta_ge _
  · intro ℓ g
    have hg : g.val ∉ FS.gifted := g.property
    have himg : ∀ h : Fin ns, ℓ ≤ h → giftPerm τ θ s A h ∈ Tset FS ℓ.val := by
      intro h hlh
      simp only [Tset, Finset.mem_union, List.mem_toFinset]
      by_cases hh : h.val < FS.removals.length
      · left
        rw [perm_lt hnd h hh, List.mem_map]
        refine ⟨FS.removals[h.val]'hh, ?_, rfl⟩
        rw [List.mem_iff_getElem]
        refine ⟨h.val - ℓ.val, by simp; omega, ?_⟩
        simp only [List.getElem_drop]
        have h3 : ℓ.val ≤ h.val := hlh
        congr 1
        omega
      · right
        push Not at hh
        exact (hI.act _).2 (perm_ge hnd h hh)
    have hsum : ∑ h ∈ Finset.univ.filter (fun h => ℓ ≤ h), giftResidual τ θ s A h g =
        ∑ a ∈ (Finset.univ.filter (fun h => ℓ ≤ h)).image (giftPerm τ θ s A), A a g.val := by
      rw [Finset.sum_image (fun x _ y _ hxy => perm_injective hnd hxy)]
      rfl
    rw [hsum]
    show _ ≤ giftDelta τ θ s A (giftPerm τ θ s A ℓ)
    by_cases hl : ℓ.val < FS.removals.length
    · rw [hDlt ℓ hl]
      refine le_trans ?_ ((hI.snap ℓ.val hl g.val hg).trans (le_max_left _ _))
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (hA i g.val).1)
      intro x hx
      obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
      exact himg h (Finset.mem_filter.1 hh).2
    · push Not at hl
      rw [hDge ℓ hl]
      have hsub : (Finset.univ.filter (fun h => ℓ ≤ h)).image (giftPerm τ θ s A) ⊆ FS.active := by
        intro x hx
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hx
        have hlh : ℓ.val ≤ h.val := (Finset.mem_filter.1 hh).2
        exact (hI.act _).2 (perm_ge hnd h (le_trans hl hlh))
      have h1 : ∑ a ∈ (Finset.univ.filter (fun h => ℓ ≤ h)).image (giftPerm τ θ s A), A a g.val
          ≤ colSum A FS.active g.val :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hA i g.val).1)
      rcases hI.fin hdone with h0 | h0 | h0
      · have : (Finset.univ.filter (fun h => ℓ ≤ h)).image (giftPerm τ θ s A) = ∅ :=
          Finset.subset_empty.1 (h0 ▸ hsub)
        rw [this, Finset.sum_empty]; exact hs.le
      · exact (h1.trans (colSum_le_lam A _ _ hg)).trans h0.le
      · exact absurd (h0 g.val) hg

lemma delta_le (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) (i : Fin ns) :
    giftDelta τ θ s A i ≤ max (ns : ℝ) s := by
  have hI := inv_run (τ := τ) hA hθ hs
  unfold giftDelta
  cases h : (giftRun τ θ s A).removals.find? (fun e => decide (e.1 = i)) with
  | none => exact le_max_right _ _
  | some e =>
    have h1 := List.mem_of_find?_eq_some h
    exact max_le_max_right _ (hI.bnd e h1)

lemma perm_bijective (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) (hθ : 0 ≤ θ) (hs : 0 < s) :
    Function.Bijective (giftPerm τ θ s A) :=
  (Finite.injective_iff_bijective).1 (perm_injective (inv_run (τ := τ) hA hθ hs).nodup)

end steps

end ProportionalGroupDivision.Main.GiftAux

namespace ProportionalGroupDivision.Main.GiftAux
open ProportionalGroupDivision.Main

lemma theta_nonneg (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C') (n n₁ k : ℕ) (hn : 0 < n)
    (hk : 0 < k) (h₂ : (n : ℝ) / k ≤ n₁) : 0 ≤ C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (n : ℝ) ≤ n₁ * k := (div_le_iff₀ hkr).1 h₂
  have hρ : (1 : ℝ) ≤ (n₁ : ℝ) * k / n := (le_div_iff₀ hnr).2 (by linarith)
  have hl : 0 ≤ Real.logb 2 (4 * ((n₁ : ℝ) * k / n)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  unfold Xi
  exact mul_nonneg hC'.le (mul_nonneg (mul_nonneg hC.le hl) (Real.sqrt_nonneg _))

lemma s_pos (n k : ℕ) (hn : 0 < n) (hk : 0 < k) : (0 : ℝ) < (n : ℝ) / k := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

end ProportionalGroupDivision.Main.GiftAux

open ProportionalGroupDivision.Main ProportionalGroupDivision.Main.GiftAux

theorem solution (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C') (n n₁ k : ℕ) (hn : 0 < n)
    (hn₁ : 0 < n₁) (hk : 0 < k) (h₁ : n₁ ≤ n) (h₂ : (n : ℝ) / k ≤ n₁) (ns m : ℕ)
    (hns : ns ≤ n₁) (A : Matrix (Fin ns) (Fin m) ℝ) (hA : ∀ i g, 0 ≤ A i g ∧ A i g ≤ 1) :
    ∃ v : Finset (Fin m),
      (v.card : ℝ) ≤ (C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n) + 1) * ns *
        Real.sqrt ((k : ℝ) / n) ∧
      ∃ (p : Equiv.Perm (Fin ns)) (Δ : Fin ns → ℝ),
        (∀ ℓ, Δ (p ℓ) ≤ n₁ ∧ (n : ℝ) / k ≤ Δ (p ℓ)) ∧ Antitone (Δ ∘ p) ∧
        IsStructured (fun (ℓ : Fin ns) (g : {g : Fin m // g ∉ v}) => A (p ℓ) g) (Δ ∘ p) ∧
        ∀ j : Fin ns,
          C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n) * Real.sqrt (Δ j) ≤
            max (∑ g ∈ v, A j g)
              (C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n) * Real.sqrt ((n : ℝ) / k)) := by
  let τ : TieOrder ns m := ⟨Equiv.refl _, Equiv.refl _⟩
  have hθ := theta_nonneg C C' hC hC' n n₁ k hn hk h₂
  have hs := s_pos n k hn hk
  have h12 := ProportionalGroupDivision.Main.claim_12 C C' hC hC' n n₁ k hn hn₁ hk h₁ h₂ ns m hns A hA τ
  refine ⟨giftedSet τ (C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n)) ((n : ℝ) / k) A,
    ProportionalGroupDivision.Main.claim_11 C C' hC hC' n n₁ k hn hn₁ hk h₁ h₂ ns m hns A hA τ,
    Equiv.ofBijective _ (perm_bijective (τ := τ) hA hθ hs),
    giftDelta τ (C' * Xi C ((n₁ : ℝ) * k / n) ((n₁ : ℝ) * k / n)) ((n : ℝ) / k) A,
    ?_, h12.2.1, h12,
    ProportionalGroupDivision.Main.claim_13 C C' hC hC' n n₁ k hn hn₁ hk h₁ h₂ ns m hns A hA τ⟩
  intro ℓ
  refine ⟨(delta_le (τ := τ) hA hθ hs _).trans (max_le (by exact_mod_cast hns) h₂), delta_ge _⟩

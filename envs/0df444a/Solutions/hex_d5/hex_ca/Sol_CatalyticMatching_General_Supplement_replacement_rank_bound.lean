-- Prove2me | solution 1 for CatalyticMatching.General.Supplement.replacement_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T08:33:24.805107+00:00
-- url     : https://prove2.me/submissions/ca6b0572-60f5-4112-9618-cc0f28b97737

import Definitions.hex_b3.hex_dc.Def_CatalyticMatching_General_Supplement_MixedMatrix

open CatalyticMatching.General.Supplement

namespace P2M_d5ca86ff

open Module Submodule

lemma mixedSubst_apply_none {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (x : Fin r) (y : Fin c) (h : A x y = none) :
    mixedSubst A a x y = a ⟨(x, y), h⟩ := by
  unfold mixedSubst
  split
  · rfl
  · rename_i s h'
    rw [h] at h'
    cases h'

lemma mixedSubst_apply_some {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (x : Fin r) (y : Fin c) (s : F) (h : A x y = some s) :
    mixedSubst A a x y = algebraMap F F s := by
  unfold mixedSubst
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i s' h'
    rw [h] at h'
    cases h'
    rfl

lemma eval_perturb_ne {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (i : MixedVar A) (t : F)
    (x : Fin r) (y : Fin c) (hxy : (x, y) ≠ i.1) :
    mixedEval A (perturbVar a i t) x y = mixedEval A a x y := by
  unfold mixedEval
  rcases hA : A x y with _ | s
  · rw [mixedSubst_apply_none A _ x y hA, mixedSubst_apply_none A _ x y hA]
    unfold perturbVar
    refine Function.update_of_ne ?_ t a
    intro heq
    apply hxy
    exact congrArg Subtype.val heq
  · rw [mixedSubst_apply_some A _ x y s hA, mixedSubst_apply_some A _ x y s hA]

lemma eval_perturb_eq {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (i : MixedVar A) (t : F) :
    mixedEval A (perturbVar a i t) i.1.1 i.1.2 = t := by
  unfold mixedEval
  rw [mixedSubst_apply_none A _ i.1.1 i.1.2 i.2]
  have : (⟨(i.1.1, i.1.2), i.2⟩ : MixedVar A) = i := Subtype.ext rfl
  rw [this]
  unfold perturbVar
  exact Function.update_self _ _ _

/-- Abstract rank-one-family lemma. -/
lemma rank_le_of_two {F : Type} [Field F] {r c : ℕ}
    (M : F → Matrix (Fin r) (Fin c) F) (p : Fin r) (q : Fin c)
    (hcol : ∀ s t (j : Fin c), j ≠ q → (M t).col j = (M s).col j)
    (hq : ∀ s t, (M t).col q = (M s).col q + (t - s) • (Pi.single p 1 : Fin r → F))
    (s t : F) (hst : s ≠ t) (k : ℕ) (hs : (M s).rank = k) (ht : (M t).rank = k) (t' : F) :
    (M t').rank ≤ k := by
  classical
  set W : Submodule F (Fin r → F) := span F ((M s).col '' {j | j ≠ q}) with hW
  have hspan : ∀ u, span F (Set.range (M u).col) = F ∙ (M u).col q ⊔ W := by
    intro u
    have h1 : Set.range (M u).col = insert ((M u).col q) ((M s).col '' {j | j ≠ q}) := by
      ext v
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases hj : j = q
        · left; rw [hj]
        · right; exact ⟨j, hj, (hcol s u j hj).symm⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨q, rfl⟩
        · exact ⟨j, hcol s u j hj⟩
    rw [h1, span_insert]
  have hrank : ∀ u, (M u).rank = finrank F (F ∙ (M u).col q ⊔ W : Submodule F (Fin r → F)) := by
    intro u
    rw [Matrix.rank_eq_finrank_span_cols, hspan u]
  have f1 : ∀ v : Fin r → F,
      finrank F (F ∙ v ⊔ W : Submodule F (Fin r → F)) ≤ finrank F W + 1 := by
    intro v
    have h1 := finrank_add_le_finrank_add_finrank (F ∙ v) W
    have h2 : finrank F (F ∙ v) ≤ 1 := by
      have := finrank_span_le_card (R := F) ({v} : Set (Fin r → F))
      simpa using this
    omega
  have f3 : ∀ v : Fin r → F, v ∈ W →
      finrank F (F ∙ v ⊔ W : Submodule F (Fin r → F)) = finrank F W := by
    intro v hv
    rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hv)]
  have f4 : ∀ v : Fin r → F, v ∉ W →
      finrank F W < finrank F (F ∙ v ⊔ W : Submodule F (Fin r → F)) := by
    intro v hv
    apply finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_right ?_
    intro h
    apply hv
    rw [h]
    exact mem_sup_left (mem_span_singleton_self v)
  rw [hrank s] at hs
  rw [hrank t] at ht
  rw [hrank t']
  by_cases hvs : (M s).col q ∈ W
  · have hk : finrank F W = k := by rw [← hs, f3 _ hvs]
    by_cases hvt : (M t).col q ∈ W
    · have he : (Pi.single p 1 : Fin r → F) ∈ W := by
        have hdiff : (t - s) • (Pi.single p 1 : Fin r → F) ∈ W := by
          have : (t - s) • (Pi.single p 1 : Fin r → F) = (M t).col q - (M s).col q := by
            rw [hq s t]; abel
          rw [this]; exact sub_mem hvt hvs
        have hne : t - s ≠ 0 := sub_ne_zero.2 (Ne.symm hst)
        have := smul_mem W (t - s)⁻¹ hdiff
        rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
      have hvt' : (M t').col q ∈ W := by
        rw [hq s t']
        exact add_mem hvs (smul_mem W _ he)
      rw [f3 _ hvt', hk]
    · exfalso
      have := f4 _ hvt
      omega
  · have := f4 _ hvs
    have := f1 ((M t').col q)
    omega

end P2M_d5ca86ff

theorem solution {F : Type} [Field F] {r c : ℕ} (A : MixedMatrix r c F)
    (a : MixedVar A → F) (i : MixedVar A) (b : F) (k : ℕ)
    (hbase : (mixedEval A a).rank = k)
    (hequal : (mixedEval A (perturbVar a i b)).rank = k)
    (u : Tag r c)
    (hu : u ∈ rectDeficiency (mixedEval A (perturbVar a i b)) \ rectDeficiency (mixedEval A a)) :
    ∀ b' : F, b' ≠ a i → (mixedEval A (perturbVar a i b')).rank ≤ k := by
  intro b' _
  have hself : perturbVar a i (a i) = a := Function.update_eq_self i a
  have hb : b ≠ a i := by
    rintro rfl
    rw [hself] at hu
    exact hu.2 hu.1
  have hbase' : (mixedEval A (perturbVar a i (a i))).rank = k := by
    rw [hself]; exact hbase
  refine P2M_d5ca86ff.rank_le_of_two (fun t => mixedEval A (perturbVar a i t)) i.1.1 i.1.2
    ?_ ?_ (a i) b (Ne.symm hb) k hbase' hequal b'
  · intro s t j hj
    funext x
    simp only [Matrix.col_apply]
    have hne : (x, j) ≠ i.1 := by
      intro h
      apply hj
      rw [← h]
    rw [P2M_d5ca86ff.eval_perturb_ne A a i t x j hne, P2M_d5ca86ff.eval_perturb_ne A a i s x j hne]
  · intro s t
    funext x
    simp only [Matrix.col_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x = i.1.1
    · subst hx
      rw [P2M_d5ca86ff.eval_perturb_eq, P2M_d5ca86ff.eval_perturb_eq, Pi.single_eq_same]
      ring
    · have hne : (x, i.1.2) ≠ i.1 := by
        intro h
        apply hx
        rw [← h]
      rw [P2M_d5ca86ff.eval_perturb_ne A a i t x i.1.2 hne,
        P2M_d5ca86ff.eval_perturb_ne A a i s x i.1.2 hne, Pi.single_eq_of_ne hx]
      ring


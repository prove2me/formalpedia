-- Prove2me | solution 1 for MixedCloning.Optimal.youngOperator_ssyt_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:57:56.256247+00:00
-- url     : https://prove2.me/submissions/e25c3cdb-37b6-43d9-a77b-96aaee82dbff

import Definitions.hex_44.hex_fc.Def_MixedCloning_Optimal_Schur

noncomputable section
open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.Elementwise

namespace MixedCloning.Optimal
attribute [local instance] Classical.propDecidable Classical.decEq

namespace SWA7

theorem col_inj {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin d} (hT : IsSSYT L d T)
    {x y : Cell L} (hc : x.val.2 = y.val.2) (hv : T x = T y) : x = y := by
  rcases lt_trichotomy x.val.1 y.val.1 with h | h | h
  · exact absurd hv (ne_of_lt (hT.2 x y hc h))
  · exact Subtype.ext (Prod.ext h hc)
  · exact absurd hv.symm (ne_of_lt (hT.2 y x hc.symm h))

theorem col_le {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin d} (hT : IsSSYT L d T)
    {x y : Cell L} (hc : x.val.2 = y.val.2) (h : x.val.1 ≤ y.val.1) : T x ≤ T y := by
  rcases h.lt_or_eq with h | h
  · exact (hT.2 x y hc h).le
  · rw [Subtype.ext (Prod.ext h hc)]

theorem row_sum {L : YoungDiagram} {d : ℕ} (T : Cell L → Fin d) (a : Equiv.Perm (Cell L))
    (ha : ∀ c, (a c).val.1 = c.val.1) (i : ℕ) :
    ∑ c ∈ Finset.univ.filter (fun c : Cell L => c.val.1 = i), ((T (a c) : ℕ)) =
      ∑ c ∈ Finset.univ.filter (fun c : Cell L => c.val.1 = i), ((T c : ℕ)) := by
  refine Finset.sum_nbij' (fun c => a c) (fun c => a.symm c) ?_ ?_ ?_ ?_ ?_
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢; rw [ha]; exact hc
  · intro c hc; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    rw [← hc, ← ha (a.symm c)]; simp
  · intro c _; simp
  · intro c _; simp
  · intro c _; rfl

/-- Core lemma: a row permutation and a column permutation of a semistandard tableau
can only agree if the column permutation is trivial. -/
theorem fix_of_eq {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin d} (hT : IsSSYT L d T)
    (a b : Equiv.Perm (Cell L)) (ha : ∀ c, (a c).val.1 = c.val.1)
    (hb : ∀ c, (b c).val.2 = c.val.2) (h : ∀ c, T (a c) = T (b c)) : b = 1 := by
  have main : ∀ i : ℕ, ∀ c : Cell L, c.val.1 = i → T (b c) = T c := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i IH =>
      -- pointwise inequality on row i
      have hge : ∀ c : Cell L, c.val.1 = i → T c ≤ T (b c) := by
        intro c hci
        apply col_le hT (hb c).symm
        by_contra hlt
        push Not at hlt
        have h1 := IH _ (hci ▸ hlt) (b c) rfl
        -- T (b (b c)) = T (b c), both in the column of c
        have := col_inj hT (by rw [hb, hb]) h1
        have hc' : b c = c := b.injective this
        rw [hc'] at hlt
        exact lt_irrefl _ hlt
      have hsum := row_sum T a ha i
      simp only [h] at hsum
      have hle : ∀ c ∈ Finset.univ.filter (fun c : Cell L => c.val.1 = i),
          (T c : ℕ) ≤ (T (b c) : ℕ) := by
        intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
        exact hge c hc
      have heq := (Finset.sum_eq_sum_iff_of_le hle).mp hsum.symm
      intro c hci
      have := heq c (by simp [hci])
      exact Fin.ext this.symm
  ext1 c
  have := col_inj hT (hb c) (main c.val.1 c rfl)
  simp [this]

theorem young_diag {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin d} (hT : IsSSYT L d T) :
    youngOperator L d T T =
      (((Finset.univ.filter (fun p : Equiv.Perm (Cell L) => ∀ c, (p c).val.1 = c.val.1)).filter
        (fun a => T = T ∘ a.symm)).card : ℂ) := by
  unfold youngOperator
  rw [Matrix.sum_apply]
  rw [Finset.natCast_card_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rw [Matrix.sum_apply]
  rw [Finset.sum_eq_single_of_mem (1 : Equiv.Perm (Cell L)) (by simp)]
  · simp [cellPermutation]
  · intro b hb hb1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    simp only [Matrix.smul_apply, cellPermutation]
    rw [if_neg, smul_zero]
    intro hTe
    apply hb1
    have hbs : ∀ c, (b.symm c).val.2 = c.val.2 := by
      intro c; have := hb (b.symm c); simp at this; exact this.symm
    have := fix_of_eq hT a b.symm ha hbs (fun c => by
      have := congrFun hTe (a c)
      simp [Equiv.Perm.mul_def] at this
      exact this)
    rw [← Equiv.symm_symm b, this]; rfl

theorem youngOperator_ne_zero {L : YoungDiagram} {d : ℕ} {T : Cell L → Fin d}
    (hT : IsSSYT L d T) : youngOperator L d T T ≠ 0 := by
  rw [young_diag hT, Nat.cast_ne_zero]
  apply Finset.card_ne_zero_of_mem (a := 1)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun c => rfl, funext fun c => rfl⟩

end SWA7

end MixedCloning.Optimal

open MixedCloning.Optimal in
theorem solution (L : YoungDiagram) (d : ℕ) (T : Cell L → Fin d)
    (hT : IsSSYT L d T) : ∃ w : Cell L → Fin d, youngOperator L d w T ≠ 0 :=
  ⟨T, MixedCloning.Optimal.SWA7.youngOperator_ne_zero hT⟩

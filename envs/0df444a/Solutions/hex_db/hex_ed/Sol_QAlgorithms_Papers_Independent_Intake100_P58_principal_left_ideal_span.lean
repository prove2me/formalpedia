-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P58.principal_left_ideal_span
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-11T00:01:31.287177+00:00
-- url     : https://prove2.me/submissions/464fd0d0-240a-472a-84ed-3aa193d8ba66

import Definitions.hex_18.hex_01.Def_QAlgorithms_Papers_Independent_Intake100_P58

open scoped BigOperators Classical

namespace QAlgorithms.Papers.Independent.Intake100.P58

open Accepted

variable {R : Type*} [CommRing R] {k : ℕ}

-- Probe94c-1: relation extraction kit at n=2. All via RingQuot.mkAlgHom_rel + simpa.

private theorem hex (P : NonsplitParameters R k) :
    x P * e P = algebraMap R (TwoStrandBMW P) (P.lam : R) * e P := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.xe (P := P) (n := 2) 1 (by norm_num))
  simpa only [x, e, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, AlgHom.commutes] using h

private theorem hxe (P : NonsplitParameters R k) :
    xInv P * e P = algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) * e P := by
  have hsk := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.skein (P := P) (n := 2) 1 (by norm_num))
  have hsk' : x P - xInv P = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (1 - e P) := by
    simpa only [x, xInv, e, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_sub, map_one, AlgHom.commutes, skeinDelta] using hsk
  have hsq : e P ^ 2 = algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P) * e P := by
    have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.squareE (P := P) (n := 2) 1 (by norm_num))
    simpa only [e, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_pow, map_mul, AlgHom.commutes, QAlgorithms.Papers.Independent.Gap48.P01.loopZero] using h
  have hmul : (x P - xInv P) * e P = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (1 - e P) * e P := by rw [hsk']
  have hlin : x P * e P - xInv P * e P
      = algebraMap R (TwoStrandBMW P) (skeinDelta P) * e P - algebraMap R (TwoStrandBMW P) (skeinDelta P) * (e P ^ 2) := by
    calc x P * e P - xInv P * e P = (x P - xInv P) * e P := by rw [sub_mul]
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (1 - e P) * e P := hmul
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P) * e P - algebraMap R (TwoStrandBMW P) (skeinDelta P) * (e P ^ 2) := by simp only [mul_sub, sub_mul, mul_one, pow_two, mul_assoc]
  rw [hex P, hsq] at hlin
  have hg : (algebraMap R (TwoStrandBMW P) (P.lam : R) - algebraMap R (TwoStrandBMW P) (skeinDelta P) * 1
      + algebraMap R (TwoStrandBMW P) (skeinDelta P) * algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P))
      = algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) := by
    have hscalar : (P.lam : R) - skeinDelta P * 1
        + skeinDelta P * QAlgorithms.Papers.Independent.Gap48.P01.loopZero P
        = (↑P.lam⁻¹ : R) := by
      simp only [skeinDelta, QAlgorithms.Papers.Independent.Gap48.P01.loopZero]
      have hground := P.ground
      linear_combination hground
    calc (algebraMap R (TwoStrandBMW P) (P.lam : R) - algebraMap R (TwoStrandBMW P) (skeinDelta P) * 1
        + algebraMap R (TwoStrandBMW P) (skeinDelta P) * algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P))
        = algebraMap R (TwoStrandBMW P) ((P.lam : R) - skeinDelta P * 1
          + skeinDelta P * QAlgorithms.Papers.Independent.Gap48.P01.loopZero P) := by
          simp [map_sub, map_add, map_mul]
      _ = algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) := by rw [hscalar]
  have : xInv P * e P = (algebraMap R (TwoStrandBMW P) (P.lam : R) - algebraMap R (TwoStrandBMW P) (skeinDelta P) * 1
      + algebraMap R (TwoStrandBMW P) (skeinDelta P) * algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P)) * e P := by
    have h3 : (algebraMap R (TwoStrandBMW P) (P.lam : R) - algebraMap R (TwoStrandBMW P) (skeinDelta P) * 1
        + algebraMap R (TwoStrandBMW P) (skeinDelta P) * algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P)) * e P
        = algebraMap R (TwoStrandBMW P) (P.lam : R) * e P - algebraMap R (TwoStrandBMW P) (skeinDelta P) * e P
          + algebraMap R (TwoStrandBMW P) (skeinDelta P) * (algebraMap R (TwoStrandBMW P) (QAlgorithms.Papers.Independent.Gap48.P01.loopZero P) * e P) := by simp only [add_mul, sub_mul, mul_one, mul_assoc]
    rw [h3]
    have h4 : xInv P * e P = algebraMap R (TwoStrandBMW P) (P.lam : R) * e P
        - (algebraMap R (TwoStrandBMW P) (P.lam : R) * e P - xInv P * e P) := by abel
    rw [h4, hlin]; abel
  rw [hg] at this
  exact this

private theorem hyxye (P : NonsplitParameters R k) :
    y P * x P * y P * e P = algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) * e P := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.unwrapL (P := P) (n := 2) (by norm_num))
  simpa only [y, x, e, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, AlgHom.commutes] using h

private theorem hbraid (P : NonsplitParameters R k) :
    x P * y P * x P * y P = y P * x P * y P * x P := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.affine (P := P) (n := 2) (by norm_num))
  simpa only [y, x, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul] using h

private theorem hinvL (P : NonsplitParameters R k) : x P * xInv P = 1 := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.invL (P := P) (n := 2) 1 (by norm_num))
  simpa only [x, xInv, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_one] using h

private theorem hinvR (P : NonsplitParameters R k) : xInv P * x P = 1 := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.invR (P := P) (n := 2) 1 (by norm_num))
  simpa only [x, xInv, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_one] using h

private theorem hyInvL (P : NonsplitParameters R k) : y P * yInv P = 1 := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.yInvL (P := P) (n := 2) (by norm_num))
  simpa only [y, yInv, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_one] using h

private theorem hyInvR (P : NonsplitParameters R k) : yInv P * y P = 1 := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.yInvR (P := P) (n := 2) (by norm_num))
  simpa only [y, yInv, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_one] using h

private theorem hcyclo (P : NonsplitParameters R k) :
    y P ^ k = ∑ j : Fin k, algebraMap R (TwoStrandBMW P) (P.coeff j) * y P ^ j.val := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.cyclotomic (P := P) (n := 2) (by norm_num))
  simpa only [y, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_pow, map_sum, map_mul, AlgHom.commutes] using h

private theorem hloop (P : NonsplitParameters R k) (m : Fin k) :
    e P * y P ^ m.val * e P = algebraMap R (TwoStrandBMW P) (P.loop m) * e P := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.loop (P := P) (n := 2) m (by norm_num))
  simpa only [y, e, QAlgorithms.Papers.Independent.Gap48.P01.Y, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_pow, map_mul, AlgHom.commutes] using h

private theorem hskein (P : NonsplitParameters R k) :
    x P - xInv P = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (1 - e P) := by
  have h := RingQuot.mkAlgHom_rel R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel.skein (P := P) (n := 2) 1 (by norm_num))
  simpa only [x, xInv, e, QAlgorithms.Papers.Independent.Gap48.P01.X, QAlgorithms.Papers.Independent.Gap48.P01.E, QAlgorithms.Papers.Independent.Gap48.P01.presentationMap, map_mul, map_sub, map_one, AlgHom.commutes, skeinDelta] using h


def spanYE (P : NonsplitParameters R k) : Submodule R (TwoStrandBMW P) :=
  Submodule.span R (Set.range fun i : Fin k => y P ^ i.val * e P)

private theorem gen_mem94 (P : NonsplitParameters R k) (i : Fin k) :
    y P ^ i.val * e P ∈ spanYE P :=
  Submodule.subset_span ⟨i, rfl⟩

private theorem scalar_mem94 (P : NonsplitParameters R k) (r : R) {z : TwoStrandBMW P}
    (hz : z ∈ spanYE P) : algebraMap R (TwoStrandBMW P) r * z ∈ spanYE P := by
  have h := Submodule.smul_mem (spanYE P) r hz
  rwa [Algebra.smul_def] at h

private theorem smul_mul_eq {k : ℕ} {P : NonsplitParameters R k} (a : TwoStrandBMW P) (r : R) (z : TwoStrandBMW P) :
    a * (r • z) = r • (a * z) := by
  calc a * (r • z) = a * (algebraMap R (TwoStrandBMW P) r * z) := by rw [Algebra.smul_def]
    _ = (a * algebraMap R (TwoStrandBMW P) r) * z := by rw [mul_assoc]
    _ = (algebraMap R (TwoStrandBMW P) r * a) * z := by rw [Algebra.commutes]
    _ = algebraMap R (TwoStrandBMW P) r * (a * z) := by rw [mul_assoc]
    _ = r • (a * z) := by rw [Algebra.smul_def]

private theorem e_mem94 (P : NonsplitParameters R k) : e P ∈ spanYE P := by
  have h := gen_mem94 P ⟨0, P.positive⟩
  simpa using h


private theorem pow_split_y (P : NonsplitParameters R k) {n : ℕ} (hn : 1 ≤ n) :
    y P ^ n = y P * y P ^ (n - 1) := by
  have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
  have h2 : y P ^ n = y P ^ ((n - 1) + 1) := congrArg (fun m => y P ^ m) h1
  rw [h2, pow_succ']

private theorem yInv_e_mem (P : NonsplitParameters R k) : yInv P * e P ∈ spanYE P := by
  have hk1 : 1 ≤ k := P.positive
  have hpowk : y P ^ k = y P * y P ^ (k - 1) := pow_split_y P hk1
  have hLHS : yInv P * (y P ^ k * e P) = y P ^ (k - 1) * e P := by
    calc yInv P * (y P ^ k * e P) = yInv P * ((y P * y P ^ (k - 1)) * e P) := by rw [hpowk]
      _ = (yInv P * y P) * (y P ^ (k - 1) * e P) := by simp only [mul_assoc]
      _ = y P ^ (k - 1) * e P := by rw [hyInvR P, one_mul]
  have key : yInv P * (y P ^ k * e P)
      = ∑ j : Fin k, algebraMap R (TwoStrandBMW P) (P.coeff j) * (yInv P * (y P ^ j.val * e P)) := by
    rw [hcyclo P]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro j _
    calc yInv P * (algebraMap R (TwoStrandBMW P) (P.coeff j) * (y P ^ j.val * e P))
        = (yInv P * algebraMap R (TwoStrandBMW P) (P.coeff j)) * (y P ^ j.val * e P) := by
          rw [mul_assoc]
      _ = (algebraMap R (TwoStrandBMW P) (P.coeff j) * yInv P) * (y P ^ j.val * e P) := by
          rw [Algebra.commutes]
      _ = algebraMap R (TwoStrandBMW P) (P.coeff j) * (yInv P * (y P ^ j.val * e P)) := by
          rw [mul_assoc]
  rw [hLHS] at key
  set j0 : Fin k := ⟨0, P.positive⟩ with hj0
  have hterm : ∀ j : Fin k, j ≠ j0 →
      algebraMap R (TwoStrandBMW P) (P.coeff j) * (yInv P * (y P ^ j.val * e P)) ∈ spanYE P := by
    intro j hj
    have hj1 : 1 ≤ j.val := by
      by_contra hcon
      push_neg at hcon
      apply hj
      ext
      simp [hj0, Nat.lt_one_iff.1 hcon]
    have hpow : y P ^ j.val = y P * y P ^ (j.val - 1) := pow_split_y P hj1
    have heq : yInv P * (y P ^ j.val * e P) = y P ^ (j.val - 1) * e P := by
      calc yInv P * (y P ^ j.val * e P) = yInv P * ((y P * y P ^ (j.val - 1)) * e P) := by rw [hpow]
        _ = (yInv P * y P) * (y P ^ (j.val - 1) * e P) := by simp only [mul_assoc]
        _ = y P ^ (j.val - 1) * e P := by rw [hyInvR P, one_mul]
    rw [heq]
    exact scalar_mem94 P _ (gen_mem94 P ⟨j.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩)
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin k => algebraMap R (TwoStrandBMW P) (P.coeff j) * (yInv P * (y P ^ j.val * e P)))
    (Finset.mem_univ j0)
  rw [← hsplit] at key
  have hrest : (∑ j ∈ Finset.univ.erase j0,
      algebraMap R (TwoStrandBMW P) (P.coeff j) * (yInv P * (y P ^ j.val * e P))) ∈ spanYE P := by
    apply sum_mem
    intro j hj
    rw [Finset.mem_erase] at hj
    exact hterm j hj.1
  have hterm0 : algebraMap R (TwoStrandBMW P) (P.coeff j0) * (yInv P * (y P ^ j0.val * e P))
      ∈ spanYE P := by
    have hgen : y P ^ (k - 1) * e P ∈ spanYE P :=
      gen_mem94 P ⟨k - 1, by omega⟩
    rw [key] at hgen
    have := Submodule.sub_mem _ hgen hrest
    simpa using this
  have hcoef : P.coeff j0 = (P.constant : R) := P.constant_eq
  have hscaled : algebraMap R (TwoStrandBMW P) (↑P.constant⁻¹)
      * (algebraMap R (TwoStrandBMW P) (P.coeff j0) * (yInv P * (y P ^ j0.val * e P))) ∈ spanYE P :=
    scalar_mem94 P _ hterm0
  have heq : algebraMap R (TwoStrandBMW P) (↑P.constant⁻¹)
      * (algebraMap R (TwoStrandBMW P) (P.coeff j0) * (yInv P * (y P ^ j0.val * e P)))
      = yInv P * e P := by
    simp only [hj0, Fin.val_zero, pow_zero, one_mul]
    rw [hcoef, ← mul_assoc, ← map_mul]
    simp
  rwa [heq] at hscaled

private theorem yInv_mem (P : NonsplitParameters R k) :
    ∀ z ∈ spanYE P, yInv P * z ∈ spanYE P := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    show yInv P * (y P ^ t.val * e P) ∈ spanYE P
    by_cases ht : t.val = 0
    · have he : y P ^ t.val * e P = e P := by rw [ht]; simp
      rw [he]
      exact yInv_e_mem P
    · have ht1 : 1 ≤ t.val := Nat.one_le_iff_ne_zero.2 ht
      have hpow : y P ^ t.val = y P * y P ^ (t.val - 1) := pow_split_y P ht1
      have heq : yInv P * (y P ^ t.val * e P) = y P ^ (t.val - 1) * e P := by
        calc yInv P * (y P ^ t.val * e P) = yInv P * ((y P * y P ^ (t.val - 1)) * e P) := by rw [hpow]
          _ = (yInv P * y P) * (y P ^ (t.val - 1) * e P) := by simp only [mul_assoc]
          _ = y P ^ (t.val - 1) * e P := by rw [hyInvR P, one_mul]
      rw [heq]
      exact gen_mem94 P ⟨t.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_mul_eq]
    exact Submodule.smul_mem _ _ hx

private theorem w_mem_of_u (P : NonsplitParameters R k) {m : ℕ} (hm : m < k)
    (hu : x P * y P ^ m * e P ∈ spanYE P) :
    xInv P * (y P ^ m * e P) ∈ spanYE P := by
  have hl := hloop P ⟨m, hm⟩
  rw [mul_assoc] at hl
  have h1 : (x P - xInv P) * (y P ^ m * e P)
      = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (y P ^ m * e P)
        - algebraMap R (TwoStrandBMW P) (skeinDelta P)
          * (algebraMap R (TwoStrandBMW P) (P.loop ⟨m, hm⟩) * e P) := by
    calc (x P - xInv P) * (y P ^ m * e P)
        = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (1 - e P) * (y P ^ m * e P) := by
          rw [hskein P]
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P)
          * ((1 - e P) * (y P ^ m * e P)) := by rw [mul_assoc]
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P)
          * (y P ^ m * e P - e P * (y P ^ m * e P)) := by rw [sub_mul, one_mul]
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (y P ^ m * e P)
          - algebraMap R (TwoStrandBMW P) (skeinDelta P) * (e P * (y P ^ m * e P)) := by
          rw [mul_sub]
      _ = algebraMap R (TwoStrandBMW P) (skeinDelta P) * (y P ^ m * e P)
          - algebraMap R (TwoStrandBMW P) (skeinDelta P)
            * (algebraMap R (TwoStrandBMW P) (P.loop ⟨m, hm⟩) * e P) := by rw [hl]
  rw [sub_mul] at h1
  have heq : xInv P * (y P ^ m * e P)
      = x P * y P ^ m * e P
        - (algebraMap R (TwoStrandBMW P) (skeinDelta P) * (y P ^ m * e P)
          - algebraMap R (TwoStrandBMW P) (skeinDelta P)
            * (algebraMap R (TwoStrandBMW P) (P.loop ⟨m, hm⟩) * e P)) := by
    calc xInv P * (y P ^ m * e P)
        = x P * y P ^ m * e P - (x P * y P ^ m * e P - xInv P * (y P ^ m * e P)) := by abel
      _ = x P * y P ^ m * e P
          - (algebraMap R (TwoStrandBMW P) (skeinDelta P) * (y P ^ m * e P)
            - algebraMap R (TwoStrandBMW P) (skeinDelta P)
              * (algebraMap R (TwoStrandBMW P) (P.loop ⟨m, hm⟩) * e P)) := by
          rw [← h1]; simp only [mul_assoc]
  rw [heq]
  apply Submodule.sub_mem _ hu
  apply Submodule.sub_mem
  · exact scalar_mem94 P _ (gen_mem94 P ⟨m, hm⟩)
  · exact scalar_mem94 P _ (scalar_mem94 P _ (e_mem94 P))

private theorem scalar_mul_assoc_eq (P : NonsplitParameters R k) (r : R) (a : TwoStrandBMW P)
    (z : TwoStrandBMW P) :
    a * (algebraMap R (TwoStrandBMW P) r * z) = algebraMap R (TwoStrandBMW P) r * (a * z) := by
  calc a * (algebraMap R (TwoStrandBMW P) r * z)
      = (a * algebraMap R (TwoStrandBMW P) r) * z := by rw [mul_assoc]
    _ = (algebraMap R (TwoStrandBMW P) r * a) * z := by rw [Algebra.commutes]
    _ = algebraMap R (TwoStrandBMW P) r * (a * z) := by rw [mul_assoc]

private theorem key_ind (P : NonsplitParameters R k) :
    ∀ m : ℕ, m < k → (x P * y P ^ m * e P ∈ spanYE P)
      ∧ (y P * x P * y P) * (x P * y P ^ m * e P) = y P ^ m * e P := by
  intro m
  induction m with
  | zero =>
    intro _
    constructor
    · simp only [pow_zero, mul_one, one_mul]
      rw [hex P]
      exact scalar_mem94 P _ (e_mem94 P)
    · simp only [pow_zero, mul_one, one_mul]
      calc (y P * x P * y P) * (x P * e P)
          = (y P * x P * y P) * (algebraMap R (TwoStrandBMW P) (P.lam : R) * e P) := by rw [hex P]
        _ = algebraMap R (TwoStrandBMW P) (P.lam : R) * ((y P * x P * y P) * e P) :=
            scalar_mul_assoc_eq P _ _ _
        _ = algebraMap R (TwoStrandBMW P) (P.lam : R)
            * (algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) * e P) := by rw [hyxye P]
        _ = e P := by
            have h1 : (P.lam : R) * (↑P.lam⁻¹ : R) = (1 : R) := Units.mul_inv P.lam
            have h2 : algebraMap R (TwoStrandBMW P) (P.lam : R)
                * (algebraMap R (TwoStrandBMW P) (↑P.lam⁻¹ : R) * e P) = e P := by
              rw [← mul_assoc, ← map_mul, h1, map_one]
              exact one_mul (e P)
            exact h2
  | succ m ih =>
    intro hm
    have hm' : m < k := lt_trans (Nat.lt_succ_self m) hm
    obtain ⟨ihU, ihP⟩ := ih hm'
    have hbraid' : x P * (y P * x P * y P ^ (m + 1) * e P)
        = (y P * x P * y P) * (x P * y P ^ m * e P) := by
      have h := congrArg (· * (y P ^ m * e P)) (hbraid P)
      simpa only [pow_succ', mul_assoc] using h
    have hkey : y P * x P * y P ^ (m + 1) * e P = xInv P * (y P ^ m * e P) := by
      calc y P * x P * y P ^ (m + 1) * e P
          = xInv P * (x P * (y P * x P * y P ^ (m + 1) * e P)) := by
            rw [← mul_assoc, hinvR P, one_mul]
        _ = xInv P * ((y P * x P * y P) * (x P * y P ^ m * e P)) := by rw [hbraid']
        _ = xInv P * (y P ^ m * e P) := by rw [ihP]
    have hWm : xInv P * (y P ^ m * e P) ∈ spanYE P := w_mem_of_u P hm' ihU
    have hUeq : x P * y P ^ (m + 1) * e P = yInv P * (xInv P * (y P ^ m * e P)) := by
      calc x P * y P ^ (m + 1) * e P
          = (yInv P * y P) * (x P * y P ^ (m + 1) * e P) := by rw [hyInvR P, one_mul]
        _ = yInv P * (y P * x P * y P ^ (m + 1) * e P) := by simp only [mul_assoc]
        _ = yInv P * (xInv P * (y P ^ m * e P)) := by rw [hkey]
    have hU : x P * y P ^ (m + 1) * e P ∈ spanYE P := by
      rw [hUeq]
      exact yInv_mem P _ hWm
    refine ⟨hU, ?_⟩
    calc (y P * x P * y P) * (x P * y P ^ (m + 1) * e P)
        = (y P * x P * y P) * (yInv P * (xInv P * (y P ^ m * e P))) := by rw [hUeq]
      _ = ((y P * x P * y P) * yInv P) * (xInv P * (y P ^ m * e P)) := by simp only [mul_assoc]
      _ = (y P * x P) * (xInv P * (y P ^ m * e P)) := by
          have hcc : (y P * x P * y P) * yInv P = y P * x P := by
            calc (y P * x P * y P) * yInv P = (y P * x P) * (y P * yInv P) := by rw [mul_assoc]
              _ = y P * x P := by rw [hyInvL P, mul_one]
          rw [hcc]
      _ = y P ^ (m + 1) * e P := by
          have hcc : x P * (xInv P * (y P ^ m * e P)) = y P ^ m * e P := by
            rw [← mul_assoc, hinvL P, one_mul]
          calc y P * x P * (xInv P * (y P ^ m * e P))
              = y P * (x P * (xInv P * (y P ^ m * e P))) := by rw [mul_assoc]
            _ = y P * (y P ^ m * e P) := by rw [hcc]
            _ = y P ^ (m + 1) * e P := by rw [pow_succ', mul_assoc]

private theorem gen_left_mem (P : NonsplitParameters R k)
    (g : TwoStrandBMW P)
    (hg : g = x P ∨ g = xInv P ∨ g = e P ∨ g = y P ∨ g = yInv P) :
    ∀ z ∈ spanYE P, g * z ∈ spanYE P := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, rfl⟩ := hz
    show g * (y P ^ t.val * e P) ∈ spanYE P
    rcases hg with rfl | rfl | rfl | rfl | rfl
    · have := (key_ind P t.val t.isLt).1
      simpa only [mul_assoc] using this
    · exact w_mem_of_u P t.isLt (key_ind P t.val t.isLt).1
    · have hl := hloop P t
      rw [mul_assoc] at hl
      have heq : e P * (y P ^ t.val * e P)
          = algebraMap R (TwoStrandBMW P) (P.loop t) * e P := hl
      rw [heq]
      exact scalar_mem94 P _ (e_mem94 P)
    · by_cases ht : t.val + 1 < k
      · have heq : y P * (y P ^ t.val * e P) = y P ^ (t.val + 1) * e P := by
          rw [pow_succ', mul_assoc]
        rw [heq]
        exact gen_mem94 P ⟨t.val + 1, ht⟩
      · have ht_eq : t.val + 1 = k := by omega
        have heq : y P * (y P ^ t.val * e P) = y P ^ k * e P := by
          have h1 : y P ^ k = y P * y P ^ t.val := by
            have hk1 : 1 ≤ k := P.positive
            have hkm : k - 1 = t.val := by omega
            rw [pow_split_y P hk1, hkm]
          rw [h1, mul_assoc]
        rw [heq, hcyclo P, Finset.sum_mul]
        apply sum_mem
        intro j _
        simpa only [mul_assoc] using scalar_mem94 P (P.coeff j) (gen_mem94 P j)
    · exact yInv_mem P _ (gen_mem94 P t)
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
  | smul r x _ hx =>
    rw [smul_mul_eq]
    exact Submodule.smul_mem _ _ hx

private theorem left_mem (P : NonsplitParameters R k) :
    ∀ a : TwoStrandBMW P, ∀ z ∈ spanYE P, a * z ∈ spanYE P := by
  intro a
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (S := R)
    (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2) a
  induction w using FreeAlgebra.induction with
  | grade0 r =>
    intro z hz
    simp only [AlgHom.commutes]
    exact scalar_mem94 P r hz
  | grade1 l =>
    intro z hz
    cases l with
    | x i inv =>
      have hi : i.val = 1 := by have h := i.property; omega
      have hsub : i = ⟨1, by norm_num⟩ := Subtype.ext hi
      subst hsub
      cases inv with
      | false =>
        have hmk : (RingQuot.mkAlgHom R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2))
            (FreeAlgebra.ι R (QAlgorithms.Papers.Independent.Gap48.P01.CyclotomicLetter.x ⟨1, by norm_num⟩ false))
            = x P := by
          simp [x, QAlgorithms.Papers.Independent.Gap48.P01.X,
            QAlgorithms.Papers.Independent.Gap48.P01.presentationMap,
            QAlgorithms.Papers.Independent.Gap48.P01.nonsplitFreeX]
        rw [hmk]
        exact gen_left_mem P _ (Or.inl rfl) z hz
      | true =>
        have hmk : (RingQuot.mkAlgHom R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2))
            (FreeAlgebra.ι R (QAlgorithms.Papers.Independent.Gap48.P01.CyclotomicLetter.x ⟨1, by norm_num⟩ true))
            = xInv P := by
          simp [xInv, QAlgorithms.Papers.Independent.Gap48.P01.X,
            QAlgorithms.Papers.Independent.Gap48.P01.presentationMap,
            QAlgorithms.Papers.Independent.Gap48.P01.nonsplitFreeX]
        rw [hmk]
        exact gen_left_mem P _ (Or.inr (Or.inl rfl)) z hz
    | e i =>
      have hi : i.val = 1 := by have h := i.property; omega
      have hsub : i = ⟨1, by norm_num⟩ := Subtype.ext hi
      subst hsub
      have hmk : (RingQuot.mkAlgHom R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2))
          (FreeAlgebra.ι R (QAlgorithms.Papers.Independent.Gap48.P01.CyclotomicLetter.e ⟨1, by norm_num⟩))
          = e P := by
        simp [e, QAlgorithms.Papers.Independent.Gap48.P01.E,
          QAlgorithms.Papers.Independent.Gap48.P01.presentationMap,
          QAlgorithms.Papers.Independent.Gap48.P01.nonsplitFreeE]
      rw [hmk]
      exact gen_left_mem P _ (Or.inr (Or.inr (Or.inl rfl))) z hz
    | y j inv =>
      have hj : j.val = 0 := by have h := j.isLt; omega
      have hsub : j = ⟨0, by norm_num⟩ := Fin.ext hj
      subst hsub
      cases inv with
      | false =>
        have hmk : (RingQuot.mkAlgHom R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2))
            (FreeAlgebra.ι R (QAlgorithms.Papers.Independent.Gap48.P01.CyclotomicLetter.y ⟨0, by norm_num⟩ false))
            = y P := by
          simp [y, QAlgorithms.Papers.Independent.Gap48.P01.Y,
            QAlgorithms.Papers.Independent.Gap48.P01.presentationMap,
            QAlgorithms.Papers.Independent.Gap48.P01.nonsplitFreeY]
        rw [hmk]
        exact gen_left_mem P _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) z hz
      | true =>
        have hmk : (RingQuot.mkAlgHom R (QAlgorithms.Papers.Independent.Gap48.P01.NonsplitBMWRel P 2))
            (FreeAlgebra.ι R (QAlgorithms.Papers.Independent.Gap48.P01.CyclotomicLetter.y ⟨0, by norm_num⟩ true))
            = yInv P := by
          simp [yInv, QAlgorithms.Papers.Independent.Gap48.P01.Y,
            QAlgorithms.Papers.Independent.Gap48.P01.presentationMap,
            QAlgorithms.Papers.Independent.Gap48.P01.nonsplitFreeY]
        rw [hmk]
        exact gen_left_mem P _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) z hz
  | mul a b iha ihb =>
    intro z hz
    rw [map_mul, mul_assoc]
    exact iha _ (ihb z hz)
  | add a b iha ihb =>
    intro z hz
    rw [map_add, add_mul]
    exact add_mem (iha z hz) (ihb z hz)

theorem principal_left_ideal_span (P : NonsplitParameters R k) (hdelta : RegularDelta P) :
    principalEIdeal P
      = Submodule.span R (Set.range fun i : Fin k => y P ^ i.val * e P) := by
  apply le_antisymm
  · unfold principalEIdeal
    apply Submodule.span_le.mpr
    rintro z ⟨a, rfl⟩
    exact left_mem P a (e P) (e_mem94 P)
  · apply Submodule.span_le.mpr
    rintro z ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨y P ^ i.val, rfl⟩

end QAlgorithms.Papers.Independent.Intake100.P58

theorem solution {R : Type*} [CommRing R] {k : ℕ}
    (P : QAlgorithms.Papers.Independent.Intake100.P58.Accepted.NonsplitParameters R k)
    (hdelta : QAlgorithms.Papers.Independent.Intake100.P58.RegularDelta P) :
    QAlgorithms.Papers.Independent.Intake100.P58.principalEIdeal P
      = Submodule.span R (Set.range fun i : Fin k =>
        QAlgorithms.Papers.Independent.Intake100.P58.y P ^ i.val
          * QAlgorithms.Papers.Independent.Intake100.P58.e P) :=
  QAlgorithms.Papers.Independent.Intake100.P58.principal_left_ideal_span P hdelta

#print axioms solution

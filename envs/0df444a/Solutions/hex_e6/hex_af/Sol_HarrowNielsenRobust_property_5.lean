-- Prove2me | solution 1 for HarrowNielsenRobust.property_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:58:23.692426+00:00
-- url     : https://prove2.me/submissions/98515f5f-006e-43ef-a96d-9927d068054a

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness

open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma isSeparableOp_smul {a b : Type*} [Fintype a] [Fintype b]
    {E : MatrixMap (a × b) (a × b) ℂ} (h : IsSeparableOp E) (c : ℝ) (hc : 0 ≤ c) :
    IsSeparableOp (((c : ℝ) : ℂ) • E) := by
  obtain ⟨N, K, L, hK⟩ := h
  refine ⟨N, fun j => ((Real.sqrt c : ℝ) : ℂ) • K j, L, fun X => ?_⟩
  have hs : star ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = ((c : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  simp only [LinearMap.smul_apply, hK X, Finset.smul_sum, smul_kronecker, conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs]

lemma isSeparableOp_add {a b : Type*} [Fintype a] [Fintype b]
    {E F : MatrixMap (a × b) (a × b) ℂ} (hE : IsSeparableOp E) (hF : IsSeparableOp F) :
    IsSeparableOp (E + F) := by
  obtain ⟨N, K, L, hK⟩ := hE
  obtain ⟨M, K', L', hK'⟩ := hF
  refine ⟨N + M, Fin.append K K', Fin.append L L', fun X => ?_⟩
  simp [Fin.sum_univ_add, hK X, hK' X]

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E F : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) (hF : IsChannel F)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    randomRob (((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F) ≤
      ENNReal.ofReal t * randomRob E + ENNReal.ofReal (1 - t) * randomRob F := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · simp
  rcases eq_or_lt_of_le ht1 with rfl | ht1'
  · simp
  have hA0 : ENNReal.ofReal t ≠ 0 := by simpa using ht0'
  have hB0 : ENNReal.ofReal (1 - t) ≠ 0 := by simpa using ht1'
  unfold randomRob relRob
  rw [ENNReal.mul_iInf_of_ne hA0 ENNReal.ofReal_ne_top,
    ENNReal.mul_iInf_of_ne hB0 ENNReal.ofReal_ne_top, ENNReal.iInf_add]
  refine le_iInf fun s => ?_
  rw [ENNReal.mul_iInf_of_ne hA0 ENNReal.ofReal_ne_top, ENNReal.iInf_add]
  refine le_iInf fun hs => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun s' => ?_
  rw [ENNReal.mul_iInf_of_ne hB0 ENNReal.ofReal_ne_top, ENNReal.add_iInf]
  refine le_iInf fun hs' => ?_
  set r : ℝ≥0 := t.toNNReal * s + (1 - t).toNNReal * s'
  have hsep := isSeparableOp_add (isSeparableOp_smul hs t ht0) (isSeparableOp_smul hs' (1 - t) (by linarith))
  have heq : ((t : ℝ) : ℂ) • (E + ((s : ℝ) : ℂ) • depol (a × b)) +
      ((1 - t : ℝ) : ℂ) • (F + ((s' : ℝ) : ℂ) • depol (a × b)) =
      ((t : ℝ) : ℂ) • E + ((1 - t : ℝ) : ℂ) • F + ((r : ℝ) : ℂ) • depol (a × b) := by
    have hr : ((r : ℝ) : ℂ) = (t : ℂ) * (s : ℝ) + ((1 - t : ℝ) : ℂ) * (s' : ℝ) := by
      simp [r, Real.coe_toNNReal _ ht0, Real.coe_toNNReal _ (by linarith : (0:ℝ) ≤ 1 - t)]
    rw [hr, smul_add, smul_add, smul_smul, smul_smul, add_smul]
    abel
  rw [heq] at hsep
  refine (iInf₂_le r hsep).trans (le_of_eq ?_)
  simp only [r, ENNReal.coe_add, ENNReal.coe_mul, ENNReal.ofReal]

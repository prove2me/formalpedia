-- Prove2me | solution 1 for PositivityTheory.Rg.Sw.Glob.FTD.ftLoc_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:37:59.375665+00:00
-- url     : https://prove2.me/submissions/7b523e1a-c890-49b6-ba88-9ad6bce4604a

import Definitions.hex_25.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocalL2IsometryAlt
import Definitions.hex_b0.hex_07.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_ReTraceEq
import Theorems.hex_14.hex_5a.Thm_PositivityTheory_Rg_Sw_Glob_FTD_Dlin_apply
import Theorems.hex_f9.hex_08.Thm_PositivityTheory_Rg_Sw_Glob_FTD_Mt_apply
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
namespace PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
theorem haar_Lc : ∃ c : ℝ, 0 < c ∧ ∀ F : V m n → ℂ, Continuous F →
    ∫ y : Fin m → Fin n → ℂ, F (Lc y) = (c : ℂ) * ∫ w, F w := by
  haveI : (volume : Measure (Fin m → Fin n → ℂ)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  haveI : (Measure.map (Lc (m := m) (n := n)) volume).IsAddHaarMeasure :=
    (Lc (m := m) (n := n)).isAddHaarMeasure_map volume
  have hmap := Measure.isAddLeftInvariant_eq_smul (Measure.map (Lc (m := m) (n := n)) volume)
    (volume : Measure (V m n))
  set c := (Measure.map (Lc (m := m) (n := n)) volume).addHaarScalarFactor (volume : Measure (V m n)) with hc
  refine ⟨(c : ℝ), NNReal.coe_pos.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _), fun F _ => ?_⟩
  calc ∫ y, F (Lc y) = ∫ w, F w ∂(Measure.map (Lc (m := m) (n := n)) volume) :=
        (integral_map_equiv (Lc (m := m) (n := n)).toHomeomorph.toMeasurableEquiv F).symm
    _ = ∫ w, F w ∂(c • (volume : Measure (V m n))) := by rw [← hmap]
    _ = (c : ℂ) * ∫ w, F w := by
        rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
end PositivityTheory.Rg.Sw.Glob.FTD
end
end
section
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
namespace PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
theorem inner_Lc (y v : Fin m → Fin n → ℂ) :
    inner ℝ (Lc y) (Lc v) = ∑ a, ∑ j, ((starRingEnd ℂ) (v a j) * y a j).re := by
  have hL : ∀ z : Fin m → Fin n → ℂ, Lc z = creL z := fun _ => rfl
  rw [hL, hL, PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_congr rfl]
  intro a _
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [creL, Fin.sum_univ_two, Complex.mul_re]
end PositivityTheory.Rg.Sw.Glob.FTD
end
end
section
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
namespace PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
theorem re_trace_eq (ε : Fin m → Bool) (u y : Fin m → Fin n → ℂ) :
    (((Matrix.of u)ᴴ * Matrix.diagonal (sgn ε) * Matrix.of y).trace).re = inner ℝ (Lc y) (Lc (Dlin ε u)) := by
  rw [inner_Lc, Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_diagonal, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    Dlin_apply, map_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (starRingEnd ℂ) (sgn ε a) = sgn ε a := by
    simp only [sgn]; split_ifs <;> simp
  rw [hs, ← Complex.star_def]
  simp only [Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring_nf
end PositivityTheory.Rg.Sw.Glob.FTD
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Real
open scoped FourierTransform Matrix ComplexConjugate
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob PositivityTheory.Rg.Sw.Glob.FTD
variable {m n : ℕ}
theorem solution (ε : Fin m → Bool) (t : ℝ) (ht : t ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SchwartzMap (Fin m → Fin n → ℂ) ℂ) (u : Fin m → Fin n → ℂ),
      ftLoc ε t (⇑S) u = (c : ℂ) * 𝓕 (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lc (m := m) (n := n)).symm S)
        (Mt ε t ht u) := by
  obtain ⟨c, hc, hH⟩ := haar_Lc (m := m) (n := n)
  refine ⟨c, hc, fun S u => ?_⟩
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← hH (fun v => Complex.exp (↑(-2 * π * inner ℝ v (Mt ε t ht u)) * Complex.I) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (Lc (m := m) (n := n)).symm S) v) ?_]
  · simp only [ftLoc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [re_trace_eq, Mt_apply, real_inner_smul_right, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
      Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul]
    rw [mul_comm]
    congr 2
    push_cast
    field_simp
  · fun_prop

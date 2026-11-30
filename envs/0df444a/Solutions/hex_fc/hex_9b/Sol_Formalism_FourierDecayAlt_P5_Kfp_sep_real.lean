-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.Kfp.sep_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:28:01.862931+00:00
-- url     : https://prove2.me/submissions/96a1ba4a-1bd1-41a4-8d46-aafe825c0e49

import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_01.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_QuadraticFormTwoTwo_RadialDecompositionOfParts
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_38.hex_ce.Def_Formalism_HermitianCurvature_TopDensNonnegOfKappa
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_dc.hex_ef.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_cb_eq_of_prod_eq
import Theorems.hex_6e.hex_ce.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_cb_eval_xPoly
import Theorems.hex_d5.hex_dc.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_cb_rho_anti
import Theorems.hex_2d.hex_a5.Thm_Formalism_FourierDecayAlt_Q_LieAlgebraWeightVectors_cb_ty_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.Kfp
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5.Kfp
theorem _root_.solution {P : M.Par} (hP : P.OK) :
    ∃ Y₀ : ℝ, Function.Injective (fun ρ : M.Ty P => M.xC P ρ (Y₀ : ℂ)) := by
  classical
  have gP : ∀ i ∈ Icc 1 (P.k - 1), P.lo i ≤ P.hi i := hP.gap
  have hne : ∀ σ σ' : M.Ty P, σ ≠ σ' → LieAlgebraWeightVectors.cb_xPoly P σ - LieAlgebraWeightVectors.cb_xPoly P σ' ≠ 0 := by
    intro σ σ' hss h0
    apply hss
    have hx : ∀ Y, M.xC P σ Y = M.xC P σ' Y := by
      intro Y
      rw [← LieAlgebraWeightVectors.cb_eval_xPoly, ← LieAlgebraWeightVectors.cb_eval_xPoly, sub_eq_zero.mp h0]
    have e := LieAlgebraWeightVectors.cb_eq_of_prod_eq (n := P.k - 1) (LieAlgebraWeightVectors.cb_rho_anti _ gP σ) (LieAlgebraWeightVectors.cb_rho_anti _ gP σ') hx
    exact LieAlgebraWeightVectors.cb_ty_ext _ (fun j => e _ (Finset.mem_Icc.mpr ⟨by omega, by have := j.2; omega⟩))
  obtain ⟨Y₀, hY⟩ := Infinite.exists_notMem_finset
    (((Finset.univ : Finset (M.Ty P × M.Ty P)).biUnion
      (fun q => if q.1 = q.2 then ∅ else (LieAlgebraWeightVectors.cb_xPoly P q.1 - LieAlgebraWeightVectors.cb_xPoly P q.2).roots.toFinset)).image
        Complex.re)
  refine ⟨Y₀, fun σ σ' h => ?_⟩
  by_contra hss
  apply hY
  rw [Finset.mem_image]
  refine ⟨(Y₀ : ℂ), ?_, Complex.ofReal_re Y₀⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨(σ, σ'), ?_⟩
  rw [if_neg hss, Multiset.mem_toFinset, Polynomial.mem_roots (hne σ σ' hss), Polynomial.IsRoot.def,
    Polynomial.eval_sub, LieAlgebraWeightVectors.cb_eval_xPoly, LieAlgebraWeightVectors.cb_eval_xPoly, sub_eq_zero]
  exact h
end Formalism.FourierDecayAlt.P5.Kfp

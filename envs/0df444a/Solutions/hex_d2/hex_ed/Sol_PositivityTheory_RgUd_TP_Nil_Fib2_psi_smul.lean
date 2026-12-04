-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Fib2.psi_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:21:26.532478+00:00
-- url     : https://prove2.me/submissions/f8414a64-2193-4f24-a2f1-c06bfe18b9d9

import Definitions.hex_28.hex_6f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousOnZpart
import Definitions.hex_5f.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_IntegralPartFibres_ContinuousLinearMat
import Definitions.hex_2d.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_LocallyConstantCosets_PsiBiUnion
import Theorems.hex_dd.hex_19.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_of_mem
import Theorems.hex_b3.hex_4e.Thm_PositivityTheory_RgUd_TP_Nil_Fib2_psi_of_not
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open scoped Pointwise
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib2
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Fib1
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
variable {Z : Subalgebra k (Matrix (Fin n) (Fin n) k)}
namespace PositivityTheory.RgUd.TP.Nil.Fib2
theorem _root_.solution (A : Set (Matrix (Fin n) (Fin n) k)) (c : ℂ) (h : Sp k n → ℂ) :
    psi Z A (c • h) = c • psi Z A h := by
  funext p
  by_cases hp : p.1 ∈ CC Z
  · rw [Pi.smul_apply, psi_of_mem hp, psi_of_mem hp, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_left_comm]
  · rw [Pi.smul_apply, psi_of_not hp, psi_of_not hp, smul_zero]
end PositivityTheory.RgUd.TP.Nil.Fib2

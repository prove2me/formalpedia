-- Prove2me | solution 2 for GlobalTheory.SwapRule.tr_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:13:50.321439+00:00
-- url     : https://prove2.me/submissions/1cfb61c0-5d07-41e8-9fe0-31bee1a9ad12

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDualPairSwapSymmetry
import Definitions.hex_2f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaRuleExchangePairMembers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.SwapRule
open MvPolynomial
local notation "FP" => Formalism.BasicNotions.TH.Pol
variable {p q r s : ℕ}
variable {V1 V2 : Type*} [AddCommGroup V1] [Module ℂ V1] [AddCommGroup V2] [Module ℂ V2]
theorem solution : tr (0 : FP r s p q →ₗ[ℂ] V2 ⊗[ℂ] V1) = 0 := by 
  first | rfl | exact map_zero _

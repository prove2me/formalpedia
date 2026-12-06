-- Prove2me | solution 3 for GlobalTheory.TopPair.grid_inCoset_weightX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T05:00:24.017723+00:00
-- url     : https://prove2.me/submissions/64e2e22f-aa45-4ede-b570-d8e184e26256

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRealThetaParameterPairThetaPartnerSignedParameStatement
import Definitions.hex_41.hex_2c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LeastSplitAuxiliaryPrimeThetaChainSpec
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContragredientThetaParamsLastRowArrows
import Theorems.hex_14.hex_0c.Thm_GlobalTheory_ColParam_inCoset_weightX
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
open GlobalTheory GlobalTheory.TopPair
open GlobalTheory.SignedHC Finset
variable (D : D7) (τ : D.what₂.Tau)
local notation "Γ" => grid D τ
theorem _root_.solution {j : ℕ} : InCoset (1 / 2) ((Γ).weightX j) := by
  first
  | exact (GlobalTheory.ColParam.inCoset_weightX j)
  | (intros; exact (GlobalTheory.ColParam.inCoset_weightX j))
  | (apply GlobalTheory.ColParam.inCoset_weightX <;> first | assumption | infer_instance)

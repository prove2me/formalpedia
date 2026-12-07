-- Prove2me | Theorems.hex_28.hex_79.Thm_GlobalTheory_NegModel_smTEquiv_tprod
-- name    : GlobalTheory.NegModel.smTEquiv_tprod
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:54.785024+00:00
-- url     : https://prove2.me/theorems/2879b7bd-7a8b-538a-bd18-47d081b6b3f6
-- title:
--   Neg Model: sm TEquiv tprod
-- statement:
--   The Neg Model construction uses the sm TEquiv tprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNegatedSpaceDiscreteSeriesModelTransport.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsNegatedSpaceDiscreteSeriesModelTransport.lean#L65-L67

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_fc.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsDiscreteSeriesNegSignatureOfIsDiscreteSeriesStatement
import Definitions.hex_bd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AutomorphicCuspFormsHermitianSpaceSignTwistStatement
import Definitions.hex_97.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignedUnitaryGroupCompatStatement
import Definitions.hex_fd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNegatedSpaceDiscreteSeriesModelTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory Matrix GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Grid
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PairLift
open GlobalTheory GlobalTheory.NegModel
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (M : DSModel V S) (θ : InfFam D) (hθ : IsInfFam θ)

theorem GlobalTheory.NegModel.smTEquiv_tprod (v : (negM M).Vec) :
    smTEquiv M θ hθ (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ fun τ => smEquiv M θ hθ τ (v τ) := by sorry

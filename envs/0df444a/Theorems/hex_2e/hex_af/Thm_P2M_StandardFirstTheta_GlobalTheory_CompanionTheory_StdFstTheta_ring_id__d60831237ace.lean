-- Prove2me | Theorems.hex_2e.hex_af.Thm_P2M_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_ring_id__d60831237ace
-- name    : P2M_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_ring_id__d60831237ace
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:01:42.434864+00:00
-- url     : https://prove2.me/theorems/2eafcf00-a5a9-5f2f-b075-c1ff8472e816
-- title:
--   P2 M Standard First Theta Global Theory Companion Theory Std Fst Theta ring id  d60831237ace: P2 M Standard First Theta Global Theory Companion Theory Std Fst Theta ring id  d60831237ace
-- statement:
--   The P2 M Standard First Theta Global Theory Companion Theory Std Fst Theta ring id  d60831237ace construction uses the P2 M Standard First Theta Global Theory Companion Theory Std Fst Theta ring id  d60831237ace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstStandardPairMemberHasThetaFunction.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstStandardPairMemberHasThetaFunction.lean#L184-L187

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_f7.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOrEqOfPlaceIdem
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_81.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerIntertwinerSchwartzBruhatIsTheta
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_bf.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousCharacterFiniteOrderIntegralUnits
import Definitions.hex_16.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstStandardPairMemberHasThetaFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open StandardFirstTheta
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open StandardFirstTheta.GlobalTheory StandardFirstTheta.GlobalTheory.CompanionTheory StandardFirstTheta.GlobalTheory.CompanionTheory.StdFstTheta
variable {D : D7}
local notation "OO" => Formalism.L2.Herm.intAf D.host.F D.host.E

theorem P2M_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_ring_id__d60831237ace {R : Type} [CommRing R] {ε d d' c z : R} (hz : d' = d + c * z) :
    1 - ε + ε * d' = (1 - ε + ε * d) + ε * (c * z) := by sorry

alias «StandardFirstTheta».«GlobalTheory».«CompanionTheory».«StdFstTheta».«ring_id'» := P2M_StandardFirstTheta_GlobalTheory_CompanionTheory_StdFstTheta_ring_id__d60831237ace

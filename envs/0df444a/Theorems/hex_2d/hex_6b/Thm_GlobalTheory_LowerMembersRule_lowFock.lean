-- Prove2me | Theorems.hex_2d.hex_6b.Thm_GlobalTheory_LowerMembersRule_lowFock
-- name    : GlobalTheory.LowerMembersRule.lowFock
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:22:23.788574+00:00
-- url     : https://prove2.me/theorems/2d6b1a03-f2f9-520f-bd20-829b0b3aa262
-- title:
--   Lower Members Rule: low Fock
-- statement:
--   The Lower Members Rule construction uses the low Fock property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerTowerLiftsVanishOnFock.lean#L91-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerTowerLiftsVanishOnFock.lean#L91-L213

import Mathlib
import Definitions.hex_f0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CartFrSgn
import Definitions.hex_0f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NoInvariantPairingSmallerFockDiscreteSeriesStatement
import Definitions.hex_70.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SignBlockDeterminantOne
import Definitions.hex_ab.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerTowerLiftsVanishOnFock
import Theorems.hex_2e.hex_d9.Thm_GlobalTheory_LieScalar_ptF_zero
import Theorems.hex_66.hex_41.Thm_GlobalTheory_LowerMembers_frame_fock_orbit
import Theorems.hex_9d.hex_9b.Thm_GlobalTheory_LowerMembers_ptF_zero
import Theorems.hex_4f.hex_40.Thm_GlobalTheory_LowerMembers_signCard_signed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LowerMembersRule
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open MeasureTheory NumberField Matrix
open GlobalTheory.Chain GlobalTheory.Chain.RealIt GlobalTheory.ChainFr GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.FockOrbit GlobalTheory.IndefiniteRowSideFullHecke.RaisingLoweringOperators
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec maxCpt)
open GlobalTheory.LowerMembers (frame_fock_orbit signCard_signed ptF_zero)
open scoped TensorProduct InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.LowerMembersRule.lowFock : ∀ (D : D7) (X : ProvA), GlobalTheory.PairLift.Inputs D X → GlobalTheory.PairLift.LowFock D X := by sorry

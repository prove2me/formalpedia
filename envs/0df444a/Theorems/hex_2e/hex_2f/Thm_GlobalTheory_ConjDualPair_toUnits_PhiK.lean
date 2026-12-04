-- Prove2me | Theorems.hex_2e.hex_2f.Thm_GlobalTheory_ConjDualPair_toUnits_PhiK
-- name    : GlobalTheory.ConjDualPair.toUnits_PhiK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:35:30.145482+00:00
-- url     : https://prove2.me/theorems/2e2f44c5-e293-58c4-9bba-ff11d06dd1b3
-- title:
--   Conj Dual Pair: to Units Phi K
-- statement:
--   The Conj Dual Pair construction uses the to Units Phi K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L17-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CuspContragredientIsCMConjTwistOfPairedInvTransp.lean#L17-L17

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_9b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspContragredientIsCMConjTwistOfPairedInvTransp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
open GlobalTheory GlobalTheory.ConjDualPair
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ConjDualPair.toUnits_PhiK : Unitary.toUnits (PhiK L a) = PhiU a (Cinf L) := by sorry

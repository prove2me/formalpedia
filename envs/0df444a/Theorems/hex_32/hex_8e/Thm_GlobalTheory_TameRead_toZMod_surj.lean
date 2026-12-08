-- Prove2me | Theorems.hex_32.hex_8e.Thm_GlobalTheory_TameRead_toZMod_surj
-- name    : GlobalTheory.TameRead.toZMod_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:56:12.182056+00:00
-- url     : https://prove2.me/theorems/328ef15b-827e-5575-81dc-534d79de3706
-- title:
--   Tame Read: to ZMod surj
-- statement:
--   The Tame Read construction uses the to ZMod surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTameInflationCharacterOfPadicIso.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsTameInflationCharacterOfPadicIso.lean#L11-L14

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_44.hex_87.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BlockSplitAll
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_0b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselWittDecomposition
import Definitions.hex_0c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsTameInflationCharacterOfPadicIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys ValuativeRel Filter Topology
open GlobalTheory GlobalTheory.TameRead

theorem GlobalTheory.TameRead.toZMod_surj (g : ℕ) [Fact g.Prime] : Function.Surjective (PadicInt.toZMod (p := g)) := by sorry

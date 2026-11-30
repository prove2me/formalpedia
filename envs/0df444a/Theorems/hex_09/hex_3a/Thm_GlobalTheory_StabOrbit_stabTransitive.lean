-- Prove2me | Theorems.hex_09.hex_3a.Thm_GlobalTheory_StabOrbit_stabTransitive
-- name    : GlobalTheory.StabOrbit.stabTransitive
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:59:27.098412+00:00
-- url     : https://prove2.me/theorems/093a7b78-9af5-59a9-8d19-74013894a6cf
-- title:
--   Stab Orbit: stab Transitive
-- statement:
--   The Stab Orbit construction uses the stab Transitive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabSelfDualLatticeTransitiveOnLength.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/StabSelfDualLatticeTransitiveOnLength.lean#L9-L10

import Mathlib
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualStabilizer
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
import Definitions.hex_24.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesisStatement
import Definitions.hex_e2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabSelfDualLatticeTransitiveOnLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.StabOrbit

theorem GlobalTheory.StabOrbit.stabTransitive : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.StabTransitive := by sorry

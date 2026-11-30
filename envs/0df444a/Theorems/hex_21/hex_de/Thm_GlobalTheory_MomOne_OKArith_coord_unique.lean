-- Prove2me | Theorems.hex_21.hex_de.Thm_GlobalTheory_MomOne_OKArith_coord_unique
-- name    : GlobalTheory.MomOne.OKArith.coord_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:02.761277+00:00
-- url     : https://prove2.me/theorems/21de26da-3db0-4ef3-9cef-76d701ba1959
-- title:
--   OKArith: coord unique
-- statement:
--   The OKArith construction uses the coord unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ImagQuadraticMaximalOrderArithmeticAtSplitPrime.lean#L31-L39

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith

theorem GlobalTheory.MomOne.OKArith.coord_unique {d : ℕ} (hd : 0 < d) {u v u' v' : ℤ}
    (h : (u : ℂ) + (v : ℂ) * wK d = u' + v' * wK d) : u = u' ∧ v = v' := by sorry

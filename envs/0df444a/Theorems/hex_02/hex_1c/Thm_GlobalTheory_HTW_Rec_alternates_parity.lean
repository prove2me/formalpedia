-- Prove2me | Theorems.hex_02.hex_1c.Thm_GlobalTheory_HTW_Rec_alternates_parity
-- name    : GlobalTheory.HTW.Rec.alternates_parity
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:12:15.293811+00:00
-- url     : https://prove2.me/theorems/021c573b-235e-4a10-a26d-562d6eeb21ea
-- title:
--   Rec: alternates parity
-- statement:
--   The Rec construction uses the alternates parity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordInertDichotomy.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TwistedDualSizeWordInertDichotomy.lean#L13-L29

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualPageWordInertPrimeDichotomyStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_69.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordInertDichotomy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec

theorem GlobalTheory.HTW.Rec.alternates_parity {n : ℕ} [NeZero n] {up : ZMod n → Bool} (h : Alternates up) :
    ∃ d : ℕ, ∀ a : ZMod n, up a = decide ((a.val + d) % 2 = 1) := by sorry

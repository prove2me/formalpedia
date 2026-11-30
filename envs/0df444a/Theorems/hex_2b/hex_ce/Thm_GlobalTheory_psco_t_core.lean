-- Prove2me | Theorems.hex_2b.hex_ce.Thm_GlobalTheory_psco_t_core
-- name    : GlobalTheory.psco_t_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:17:48.005911+00:00
-- url     : https://prove2.me/theorems/2bce8739-a060-5953-ae89-aac0be1fea2c
-- title:
--   Global Theory: psco t core
-- statement:
--   The Global Theory construction uses the psco t core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PscoTCore.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PscoTCore.lean#L8-L10

import Mathlib
import Definitions.hex_d9.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TCoefMInMMul
import Definitions.hex_af.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedDetDivergenceMemIdeal
import Definitions.hex_51.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PscoTCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.PsCo.Pc1 GlobalTheory.PsCo.Pc1.A
open GlobalTheory

theorem GlobalTheory.psco_t_core : GlobalTheory.PsCo.Cw2a.CoreCondition := by sorry

-- Prove2me | Theorems.hex_3c.hex_c3.Thm_GlobalTheory_PSer_flEquiv_apply
-- name    : GlobalTheory.PSer.flEquiv_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:50.656548+00:00
-- url     : https://prove2.me/theorems/3cc30c22-5a43-537d-8d95-10bfd34eefd5
-- title:
--   PSer: fl Equiv apply
-- statement:
--   The PSer construction uses the fl Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltIntegersCpEquivCompatibleUntilt.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltIntegersCpEquivCompatibleUntilt.lean#L50-L50

import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntilt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PSer
open GroundTheory.PAdicHodge
variable (l : ℕ) [Fact l.Prime]

theorem GlobalTheory.PSer.flEquiv_apply (x : Fl l) : flEquiv l x = flTo l x := by sorry

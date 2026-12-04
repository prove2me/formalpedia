-- Prove2me | Theorems.hex_11.hex_1c.Thm_GlobalTheory_PMon_tz_one
-- name    : GlobalTheory.PMon.tz_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:27:38.917063+00:00
-- url     : https://prove2.me/theorems/111c94be-1000-5bdd-9f40-11c5285a035f
-- title:
--   PMon: tz one
-- statement:
--   The PMon construction uses the tz one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L126-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/FiltrationZeroMembership.lean#L126-L126

import Mathlib
import Definitions.hex_25.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmSt
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst TensorProduct
open GlobalTheory GlobalTheory.PMon
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l)
variable {P}
variable (P)

theorem GlobalTheory.PMon.tz_one : tz P 1 = P.ιB P.tB := by sorry

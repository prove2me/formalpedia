-- Prove2me | Theorems.hex_2c.hex_7f.Thm_GroundTheory_PAdicHodge_integer_eq_normInteger
-- name    : GroundTheory.PAdicHodge.integer_eq_normInteger
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:55:29.736232+00:00
-- url     : https://prove2.me/theorems/2c7f7a14-e4bb-4679-98ec-d1ed40d4c0bf
-- title:
--   PAdic Hodge: integer eq norm Integer
-- statement:
--   The PAdic Hodge construction uses the integer eq norm Integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LocalBridge.lean#L63-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/LocalBridge.lean#L63-L66

import Mathlib
import Definitions.hex_8c.hex_41.Def_GroundTheory_LocalFields_Examples
import Definitions.hex_45.hex_db.Def_GroundTheory_LocalFields_Interface
import Definitions.hex_44.hex_95.Def_GroundTheory_LocalFields_Uniqueness
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_2a.hex_25.Def_GroundTheory_LocalFields_DifferentGalois
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_c3.hex_4b.Def_GroundTheory_PAdicHodge_PerfectoidField
import Definitions.hex_33.hex_82.Def_GroundTheory_PAdicHodge_LocalBridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open ValuativeRel
variable {p : ℕ} [Fact p.Prime]
variable {S : Type*} [SetLike S (PadicAlgCl p)] [SubfieldClass S (PadicAlgCl p)] (s : S)

theorem GroundTheory.PAdicHodge.integer_eq_normInteger : 𝒪[s] = normInteger s := by sorry

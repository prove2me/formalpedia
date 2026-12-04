-- Prove2me | Theorems.hex_43.hex_8c.Thm_GlobalTheory_HoweAdelic_TrivSup_trivial_adm
-- name    : GlobalTheory.HoweAdelic.TrivSup.trivial_adm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:38.8245+00:00
-- url     : https://prove2.me/theorems/438c99e7-eb7c-5c9f-9e5a-91ef95919efb
-- title:
--   Triv Sup: trivial adm
-- statement:
--   The Triv Sup construction uses the trivial adm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L19-L23

import Mathlib
import Definitions.hex_47.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocSubSB
import Definitions.hex_37.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoatomOfFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.HoweAdelic
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.HoweAdelic GlobalTheory.HoweAdelic.TrivSup

theorem GlobalTheory.HoweAdelic.TrivSup.trivial_adm (G : Type) [Group G] [TopologicalSpace G] :
    GlobalTheory.PRep.IsAdmissible (Representation.trivial ℂ G ℂ) := by sorry

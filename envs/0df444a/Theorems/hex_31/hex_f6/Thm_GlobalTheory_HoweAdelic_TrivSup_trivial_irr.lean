-- Prove2me | Theorems.hex_31.hex_f6.Thm_GlobalTheory_HoweAdelic_TrivSup_trivial_irr
-- name    : GlobalTheory.HoweAdelic.TrivSup.trivial_irr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:53:44.936439+00:00
-- url     : https://prove2.me/theorems/31f6ec2c-301e-5380-86a2-c37c4f3ce2be
-- title:
--   Triv Sup: trivial irr
-- statement:
--   The Triv Sup construction uses the trivial irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCoatomOfFiniteLength.lean#L12-L17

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

theorem GlobalTheory.HoweAdelic.TrivSup.trivial_irr (G : Type) [Group G] : (Representation.trivial ℂ G ℂ).IsIrreducible := by sorry

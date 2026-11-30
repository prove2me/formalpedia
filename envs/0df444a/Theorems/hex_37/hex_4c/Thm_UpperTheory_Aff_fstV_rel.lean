-- Prove2me | Theorems.hex_37.hex_4c.Thm_UpperTheory_Aff_fstV_rel
-- name    : UpperTheory.Aff.fstV_rel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:26:41.71317+00:00
-- url     : https://prove2.me/theorems/374c51db-cac0-5a4d-94d7-b94e4db7f240
-- title:
--   Aff: fst V rel
-- statement:
--   The Aff construction uses the fst V rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L237-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/BothToSecondRelation.lean#L237-L240

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)

theorem UpperTheory.Aff.fstV_rel (d : ℕ) : (fstV D d).Rel := by sorry

-- Prove2me | Theorems.hex_1b.hex_88.Thm_GlobalTheory_EtC_Tr_sum_sections_eq_of_two_splittings
-- name    : GlobalTheory.EtC.Tr.sum_sections_eq_of_two_splittings
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:43.563654+00:00
-- url     : https://prove2.me/theorems/1b8875d9-91d2-510c-97d5-d51eb577f060
-- title:
--   Tr: sum sections eq of two splittings
-- statement:
--   The Tr construction uses the sum sections eq of two splittings property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeSheafSumSectionsEqOfTwoSplittings.lean#L86-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FreeSheafSumSectionsEqOfTwoSplittings.lean#L86-L149

import Mathlib
import Definitions.hex_9a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeHomExtOfCovering
import Definitions.hex_95.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FreeSheafSumSectionsEqOfTwoSplittings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.Tr
open CategoryTheory Limits AlgebraicGeometry

theorem GlobalTheory.EtC.Tr.sum_sections_eq_of_two_splittings : ∀ (R : Type) [CommRing R] {Z X V : Scheme.{0}} {f : Z ⟶ X} {y : V ⟶ X}
    {m m' : ℕ} {s : Fin m → (V ⟶ Z)} {s' : Fin m' → (V ⟶ Z)}, _root_.GlobalTheory.EtC.Tr.SplitBy f y s → _root_.GlobalTheory.EtC.Tr.SplitBy f y s' →
    ∑ j, (_root_.GlobalTheory.EtC.free R).map (yoneda.map (s j)) = ∑ j, (_root_.GlobalTheory.EtC.free R).map (yoneda.map (s' j)) := by sorry

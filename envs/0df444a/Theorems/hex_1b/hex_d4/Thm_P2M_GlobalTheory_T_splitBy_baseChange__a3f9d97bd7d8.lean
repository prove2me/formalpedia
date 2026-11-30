-- Prove2me | Theorems.hex_1b.hex_d4.Thm_P2M_GlobalTheory_T_splitBy_baseChange__a3f9d97bd7d8
-- name    : P2M_GlobalTheory_T_splitBy_baseChange__a3f9d97bd7d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:36:19.762535+00:00
-- url     : https://prove2.me/theorems/1bd4ac86-2331-5ccc-9af4-b3e14d4fa4d7
-- title:
--   P2 M Global Theory T split By base Change  a3f9d97bd7d8: P2 M Global Theory T split By base Change  a3f9d97bd7d8
-- statement:
--   The P2 M Global Theory T split By base Change  a3f9d97bd7d8 construction uses the P2 M Global Theory T split By base Change  a3f9d97bd7d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitByBaseChangeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SplitByBaseChangeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_12.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChange
import Mathlib
import Definitions.hex_72.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoveringOfForallMem
import Definitions.hex_81.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SplitByBaseChangeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_splitBy_baseChange__a3f9d97bd7d8 : ∀ {Z X V T : Scheme.{0}} {f : Z ⟶ X} {y : V ⟶ X} {m : ℕ} {s : Fin m → (V ⟶ Z)}, GlobalTheory.EtC.Tr.SplitBy f y s → ∀ (w : T ⟶ V), GlobalTheory.EtC.Tr.SplitBy f (w ≫ y) (fun j => w ≫ s j) := by sorry

alias «GlobalTheory».«T».«splitBy_baseChange'» := P2M_GlobalTheory_T_splitBy_baseChange__a3f9d97bd7d8

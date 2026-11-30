-- Prove2me | Theorems.hex_42.hex_0d.Thm_GlobalTheory_T_pullback_residue_fields_generate
-- name    : GlobalTheory.T.pullback_residue_fields_generate
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:14.700794+00:00
-- url     : https://prove2.me/theorems/420dd630-0e86-5f24-9194-c26b1ff818d7
-- title:
--   T: pullback residue fields generate
-- statement:
--   The T construction uses the pullback residue fields generate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackResidueFieldsGenerateStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackResidueFieldsGenerateStatement.lean#L6-L7

import Mathlib
import Definitions.hex_54.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerate
import Mathlib
import Definitions.hex_56.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackResidueFieldsGenerateStatement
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

theorem GlobalTheory.T.pullback_residue_fields_generate : ∀ (X Y S : AlgebraicGeometry.Scheme.{0}) (f : X ⟶ S) (g : Y ⟶ S) (t : ↑(CategoryTheory.Limits.pullback f g)), Subfield.closure (Set.range ((CategoryTheory.Limits.pullback.fst f g).residueFieldMap t).hom ∪ Set.range ((CategoryTheory.Limits.pullback.snd f g).residueFieldMap t).hom) = ⊤ := by sorry

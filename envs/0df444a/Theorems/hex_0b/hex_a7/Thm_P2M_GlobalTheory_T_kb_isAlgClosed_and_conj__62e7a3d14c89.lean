-- Prove2me | Theorems.hex_0b.hex_a7.Thm_P2M_GlobalTheory_T_kb_isAlgClosed_and_conj__62e7a3d14c89
-- name    : P2M_GlobalTheory_T_kb_isAlgClosed_and_conj__62e7a3d14c89
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:07.657131+00:00
-- url     : https://prove2.me/theorems/0ba70f48-b7a2-51f4-993a-e00b921e10d7
-- title:
--   P2 M Global Theory T kb is Alg Closed and conj  62e7a3d14c89: P2 M Global Theory T kb is Alg Closed and conj  62e7a3d14c89
-- statement:
--   The P2 M Global Theory T kb is Alg Closed and conj  62e7a3d14c89 construction uses the P2 M Global Theory T kb is Alg Closed and conj  62e7a3d14c89 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/KbIsAlgClosedAndConjStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/KbIsAlgClosedAndConjStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConjStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ

theorem P2M_GlobalTheory_T_kb_isAlgClosed_and_conj__62e7a3d14c89 : ∀ (p : ℕ) [Fact p.Prime], IsAlgClosed (kb p) ∧ (∀ x : kb p, x ≠ 0 → ∃ n : ℕ, 1 ≤ n ∧ x ^ n = 1) ∧ ∀ (F : Type) [Field F] [Finite F] (r r' : F →+* kb p), ∃ σ : OO p ≃+* OO p, ∀ (x : F) (a : OO p), IsLocalRing.residue (OO p) a = r x → IsLocalRing.residue (OO p) (σ a) = r' x := by sorry

alias «GlobalTheory».«T».«kb_isAlgClosed_and_conj'» := P2M_GlobalTheory_T_kb_isAlgClosed_and_conj__62e7a3d14c89

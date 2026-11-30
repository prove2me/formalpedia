-- Prove2me | Theorems.hex_1b.hex_02.Thm_GlobalTheory_T_atkinLehner_slash_isModularFormCoeffSeq
-- name    : GlobalTheory.T.atkinLehner_slash_isModularFormCoeffSeq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:56.980464+00:00
-- url     : https://prove2.me/theorems/1b023a86-d676-4d35-a84c-4aa15ebef586
-- title:
--   T: atkin Lehner slash is Modular Form Coeff Seq
-- statement:
--   The T construction uses the atkin Lehner slash is Modular Form Coeff Seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerSlashIsModularFormCoeffSeqStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AtkinLehnerSlashIsModularFormCoeffSeqStatement.lean#L11-L12

import Mathlib
import Definitions.hex_79.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerSlashIsModularFormCoeffSeq
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_bd.hex_b6.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ChapterMu
import Definitions.hex_03.hex_80.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_CuspidalUnitaryTwistsClaim
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_50.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AtkinLehnerSlashIsModularFormCoeffSeqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.atkinLehner_slash_isModularFormCoeffSeq : ∀ (k N l : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) (a₀ b₀ c₀ d₀ : ℤ), N * a₀ * d₀ - l * b₀ * c₀ = 1 → 1 ≤ k → 0 < N → MF k (N * l) (ch χ) a → ∃ a' : ℕ → ℂ, MF k (N * l) (ch χ⁻¹) a' ∧ qs a' = slz k !![(N : ℤ) * a₀, b₀; N * l * c₀, N * d₀] (qs a) := by sorry

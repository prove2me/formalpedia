-- Prove2me | Theorems.hex_38.hex_9e.Thm_GlobalTheory_T_character_trivial_on_sum_transvections
-- name    : GlobalTheory.T.character_trivial_on_sum_transvections
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T18:10:44.899036+00:00
-- url     : https://prove2.me/theorems/389e6d0b-bc59-5434-9896-f3c19667040a
-- title:
--   T: character trivial on sum transvections
-- statement:
--   The T construction uses the character trivial on sum transvections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnSumTransvectionsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CharacterTrivialOnSumTransvectionsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f6.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnSumTransvections
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharacterTrivialOnSumTransvectionsStatement
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_trivial_on_sum_transvections : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (X : Data E N) (φ : X.Γ →* Multiplicative ℝ) (d : ℕ) (ξ : Fin d → Fin N → E) (α : Fin d → E), (∀ i j, herm X.Gm (ξ i) (ξ j) = 0) → (∀ j, ∃ γ : X.Γ, ((γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) = transvMat X.Gm (ξ j) (α j) ∧ φ γ = 1) → ∃ γ : X.Γ, ((γ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) = 1 + ∑ j, α j • rk1 X.Gm (ξ j) (ξ j) ∧ φ γ = 1 := by sorry

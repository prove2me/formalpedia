-- Prove2me | Theorems.hex_2c.hex_6a.Thm_Formalism_FourierDecayAlt_P_PBL_block_of_choices
-- name    : Formalism.FourierDecayAlt.P.PBL.block_of_choices
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:55:33.859592+00:00
-- url     : https://prove2.me/theorems/2c6a6cbc-f247-5204-8f84-155e735f7067
-- title:
--   PBL: block of choices
-- statement:
--   The PBL construction uses the block of choices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L126-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L126-L190

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section

theorem Formalism.FourierDecayAlt.P.PBL.block_of_choices {α N : Type} [Fintype N] (Y : Finset α) (A B P : N → α → α → ℂ) (θ : N → ℝ) (R M : ℝ)
    (hθ : ∀ n, 0 ≤ θ n) (hA : ∀ n, TB.PSDOn Y (A n)) (hB : ∀ n, TB.PSDOn Y (B n)) (hR : 0 ≤ R) (hRM : R ≤ M)
    (hCS : ∀ n (c d : α → ℂ), ‖∑ p ∈ Y, ∑ q ∈ Y, c p * conj (d q) * P n p q‖ ^ 2 ≤
      R ^ 2 * ((∑ p ∈ Y, ∑ p' ∈ Y, c p * conj (c p') * A n p p').re *
        (∑ q ∈ Y, ∑ q' ∈ Y, d q * conj (d q') * B n q q').re)) :
    KB.BlockPSD Y Y (fun p q => (M : ℂ) * ∑ n, (θ n : ℂ) * A n p q) (fun p q => ∑ n, (θ n : ℂ) * P n p q)
      (fun p q => (M : ℂ) * ∑ n, (θ n : ℂ) * B n p q) := by sorry

-- Prove2me | Theorems.hex_47.hex_0a.Thm_GlobalTheory_LineZeroForm_twist_pow_ne_real
-- name    : GlobalTheory.LineZeroForm.twist_pow_ne_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:15.063316+00:00
-- url     : https://prove2.me/theorems/470a39ed-04dc-5c46-aee0-9d1fb5f45f37
-- title:
--   Line Zero Form: twist pow ne real
-- statement:
--   The Line Zero Form construction uses the twist pow ne real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L135-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonrealCharFunctionalUnique.lean#L135-L149

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_5d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatFullRankModuloTranslates
import Definitions.hex_48.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatSumSplitTensor
import Definitions.hex_bc.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonrealCharFunctionalUnique
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_27.hex_05.Thm_GlobalTheory_Phase_GaussSum_twist
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip
open scoped Matrix
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.LineZeroForm
open Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LineZeroForm.twist_pow_ne_real (χ : kˣ →* ℂˣ) (w : ℝ) (ϖ : kˣ)
    (hχ : ∀ m : ℕ, 0 < m → ∀ r : ℝ, ((χ ϖ : ℂ)) ^ m ≠ (r : ℂ)) :
    ∀ m : ℕ, 0 < m → ∀ r : ℝ, ((twist χ w ϖ : ℂ)) ^ m ≠ (r : ℂ) := by sorry

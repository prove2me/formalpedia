-- Prove2me | Theorems.hex_41.hex_44.Thm_UpperTheory_window_integer_gap_bound
-- name    : UpperTheory.window_integer_gap_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:44:29.628232+00:00
-- url     : https://prove2.me/theorems/41441f58-cd62-5829-9bc5-9991096f7d41
-- title:
--   Upper Theory: window integer gap bound
-- statement:
--   The Upper Theory construction uses the window integer gap bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WindowBoundReduction/WindowIntegerGapBound.lean#L29-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WindowBoundReduction/WindowIntegerGapBound.lean#L29-L59

import Definitions.hex_cd.hex_2a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ConjugateRepresentations_ConjugateCuspidalReps_IsConjRepRefl
import Definitions.hex_63.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_WeylCharacterRegularity_ExistsTens
import Definitions.hex_b1.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WindowBoundReduction_WindowIntegerGapBound
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_a0.hex_f6.Thm_GlobalTheory_StepData_IntM_neg
import Theorems.hex_98.hex_37.Thm_GlobalTheory_StepData_MaxM_neg
import Theorems.hex_91.hex_4a.Thm_UpperTheory_MU_neg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh UpperTheory.V.WeylC UpperTheory.V.Cj.R

theorem UpperTheory.window_integer_gap_bound :
    ∀ (a : ℕ) (m : Multiset ℂ), IsRegInt a m → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ ν : Fin a → ℕ, Antitone ν ∧ ∀ u : ℂ, ∏ k : Fin a, (u + ((a : ℂ) - 1) / 2 - (N : ℂ) - (k : ℂ) + (ν k : ℂ)) = ((m.map Neg.neg).map (u + ·)).prod := by sorry

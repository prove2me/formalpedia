-- Prove2me | Theorems.hex_2c.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_sqrt_mem
-- name    : Formalism.L2.Th1.D.GaussNormEstimates.sqrt_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T18:43:02.221764+00:00
-- url     : https://prove2.me/theorems/2c83daea-1a2a-54b8-84a4-f1d2c5e6c5f3
-- title:
--   Gauss Norm Estimates: sqrt mem
-- statement:
--   The Gauss Norm Estimates construction uses the sqrt mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L87-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L87-L162

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.D.GaussNormEstimates
variable {l : ℕ} [hl : Fact l.Prime]

theorem Formalism.L2.Th1.D.GaussNormEstimates.sqrt_mem (h2 : 2 < l) (r : ℂ_[l]) (c : ℤ) (hr : r ^ 2 = (c : ℂ_[l])) (hc : ¬ (l : ℤ) ∣ c) :
    r ∈ MaximalUnramifiedExtension l := by sorry

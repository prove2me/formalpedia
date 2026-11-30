-- Prove2me | Theorems.hex_0b.hex_29.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normKZ_one
-- name    : Formalism.L2.Th1.D.GaussNormEstimates.normKZ_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:59:37.006179+00:00
-- url     : https://prove2.me/theorems/0b2925c3-135c-53cd-99f4-84dce0b747a3
-- title:
--   Gauss Norm Estimates: norm KZ one
-- statement:
--   The Gauss Norm Estimates construction uses the norm KZ one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L188-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/GaussSumParity/KummerThetaLogarithms/SqrtInUnramifiedCompletion.lean#L188-L189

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

theorem Formalism.L2.Th1.D.GaussNormEstimates.normKZ_one {a : ℤ} (h : ¬ (l : ℤ) ∣ a) : ‖(a : MaximalUnramifiedExtension l)‖ = 1 := by sorry

-- Prove2me | Theorems.hex_24.hex_3c.Thm_GlobalTheory_ThK_OneParamLie_lie_of_exp_preserves
-- name    : GlobalTheory.ThK.OneParamLie.lie_of_exp_preserves
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:14:20.903068+00:00
-- url     : https://prove2.me/theorems/243cea85-1d1c-51a5-8953-8be021203f72
-- title:
--   One Param Lie: lie of exp preserves
-- statement:
--   The One Param Lie construction uses the lie of exp preserves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneParameterSkewHermitian.lean#L8-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneParameterSkewHermitian.lean#L8-L28

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_4b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneParameterSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.OneParamLie

theorem GlobalTheory.ThK.OneParamLie.lie_of_exp_preserves {n : ℕ} (Z A : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ t : ℝ, (NormedSpace.exp (t • Z)).conjTranspose * A * NormedSpace.exp (t • Z) = A) :
    Z.conjTranspose * A + A * Z = 0 := by sorry

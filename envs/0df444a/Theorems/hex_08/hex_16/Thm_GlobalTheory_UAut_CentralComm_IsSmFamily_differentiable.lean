-- Prove2me | Theorems.hex_08.hex_16.Thm_GlobalTheory_UAut_CentralComm_IsSmFamily_differentiable
-- name    : GlobalTheory.UAut.CentralComm.IsSmFamily.differentiable
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:32:54.285032+00:00
-- url     : https://prove2.me/theorems/081668a3-a5a7-5e7c-b626-2db0f2054cc7
-- title:
--   Is Sm Family: differentiable
-- statement:
--   The Is Sm Family construction uses the differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L86-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralOperatorCommutesLineDerivative.lean#L86-L90

import Mathlib
import Definitions.hex_84.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompFinEqZeroOfAt
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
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
noncomputable section
open GlobalTheory GlobalTheory.UAut GlobalTheory.UAut.CentralComm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
omit [NumberField E]

theorem GlobalTheory.UAut.CentralComm.IsSmFamily.differentiable {u : ℝ → GAd σ J → ℂ} (hu : IsSmFamily σ J u) (g : GAd σ J) :
    Differentiable ℝ fun s => u s g := by sorry

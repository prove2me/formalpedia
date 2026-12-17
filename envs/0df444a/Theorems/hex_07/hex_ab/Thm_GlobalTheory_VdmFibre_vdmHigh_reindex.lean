-- Prove2me | Theorems.hex_07.hex_ab.Thm_GlobalTheory_VdmFibre_vdmHigh_reindex
-- name    : GlobalTheory.VdmFibre.vdmHigh_reindex
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:15:23.173053+00:00
-- url     : https://prove2.me/theorems/07ab0ef8-c301-5b8e-a40a-da1ac03b1b4b
-- title:
--   Vdm Fibre: vdm High reindex
-- statement:
--   The Vdm Fibre construction uses the vdm High reindex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L179-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegFlLamAPowVdmCl.lean#L179-L197

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_21.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegFlLamAPowVdmCl
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.CovTestDR
noncomputable section
open GlobalTheory GlobalTheory.VdmFibre

theorem GlobalTheory.VdmFibre.vdmHigh_reindex {ι : Type} {N j : ℕ} (h : j ≤ N) (τ : ι) :
    (∏ a : Fin N, ∏ b : Fin N, if a < b ∧ j ≤ (a : ℕ) then (X (τ, b) - X (τ, a) : MvPolynomial (ι × Fin N) ℝ) else 1) =
      ∏ a : Fin (N - j), ∏ b : Fin (N - j), if a < b then
        (X (τ, blockEquiv h (Sum.inr b)) - X (τ, blockEquiv h (Sum.inr a)) : MvPolynomial (ι × Fin N) ℝ) else 1 := by sorry

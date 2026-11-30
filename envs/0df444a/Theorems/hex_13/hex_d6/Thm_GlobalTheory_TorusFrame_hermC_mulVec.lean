-- Prove2me | Theorems.hex_13.hex_d6.Thm_GlobalTheory_TorusFrame_hermC_mulVec
-- name    : GlobalTheory.TorusFrame.hermC_mulVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:48:03.56222+00:00
-- url     : https://prove2.me/theorems/13d63a91-fed3-4f08-bba4-2191b14fea2f
-- title:
--   Torus Frame: herm C mul Vec
-- statement:
--   The Torus Frame construction uses the herm C mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementConjugatedByFrameMemSpecialUnitary.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusElementConjugatedByFrameMemSpecialUnitary.lean#L29-L32

import Mathlib
import Definitions.hex_94.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitDetOfIsOrth
import Definitions.hex_ea.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementConjugatedByFrameMemSpecialUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Filter Topology GlobalTheory.SUVol GlobalTheory.RiemConst ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.TorusFrame
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TorusFrame

theorem GlobalTheory.TorusFrame.hermC_mulVec {r : ℕ} {E : Type} [Field E] (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
    (M : Matrix (Fin r) (Fin r) ℂ) (u w : Fin r → ℂ) :
    hermC τ G (M *ᵥ u) (M *ᵥ w) = u ⬝ᵥ ((Mᵀ * G.map τ * M.map (starRingEnd ℂ)) *ᵥ fun b => (starRingEnd ℂ) (w b)) := by sorry

-- Prove2me | Theorems.hex_38.hex_e6.Thm_GlobalTheory_FlagMeas_SizeMove_gram_move
-- name    : GlobalTheory.FlagMeas.SizeMove.gram_move
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:30:41.259176+00:00
-- url     : https://prove2.me/theorems/38e65532-9c46-5e50-b877-1989422d04f5
-- title:
--   Size Move: gram move
-- statement:
--   The Size Move construction uses the gram move property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L106-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GradedPieceSizesUnipotentLeviCompactMove.lean#L106-L178

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsSatFlagOne
import Definitions.hex_d3.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalCanonicalFiltrationStepsAutPoint
import Definitions.hex_cf.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointMajorantFramesGiveMajorants
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GradedPieceSizesUnipotentLeviCompactMove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas GlobalTheory.FlagMeas.SizeMove
variable {n : ℕ}

theorem GlobalTheory.FlagMeas.SizeMove.gram_move {r : ℕ} (c : Fin r → Fin n → ℂ) (hc : LinearIndependent ℂ c)
    (g k : Matrix (Fin n) (Fin n) ℂ) (hg : IsUnit g.det) (hk : kᴴ * k = 1)
    (hW : ∀ y ∈ Submodule.span ℂ (Set.range c), g *ᵥ y ∈ Submodule.span ℂ (Set.range c)) :
    ‖(Matrix.of fun a b => star ((g * k)⁻¹ *ᵥ c a) ⬝ᵥ ((g * k)⁻¹ *ᵥ c b)).det‖ *
        detOn g (Submodule.span ℂ (Set.range c)) ^ 2 =
      ‖(Matrix.of fun a b => star (c a) ⬝ᵥ c b).det‖ := by sorry

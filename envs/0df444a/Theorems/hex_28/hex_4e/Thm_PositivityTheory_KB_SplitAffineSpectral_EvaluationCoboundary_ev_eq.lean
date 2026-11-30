-- Prove2me | Theorems.hex_28.hex_4e.Thm_PositivityTheory_KB_SplitAffineSpectral_EvaluationCoboundary_ev_eq
-- name    : PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary.ev_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:16:44.795128+00:00
-- url     : https://prove2.me/theorems/284e1ac4-8a9b-5e2b-9a0c-a2f59f12cfa3
-- title:
--   Evaluation Coboundary: ev eq
-- statement:
--   The Evaluation Coboundary construction uses the ev eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EvCob.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/AffineSplittingSpan/EvCob.lean#L11-L15

import Definitions.hex_1a.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_InclInj
import Definitions.hex_72.hex_1a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_EvCob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral
open PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary
open PositivityTheory.KB

theorem PositivityTheory.KB.SplitAffineSpectral.EvaluationCoboundary.ev_eq {G : Type} [Group G] {m : ℕ} (F : (Fin (m + 1) → G) → ℝ) (z : Chn G m) :
    ev (MonoidHom.id G) F 1 z =
      Finsupp.linearCombination ℝ (fun g : Fin m → G => F fun i => (MonoidHom.id G) (Fin.partialProd g i) • (1 : G)) z := by sorry

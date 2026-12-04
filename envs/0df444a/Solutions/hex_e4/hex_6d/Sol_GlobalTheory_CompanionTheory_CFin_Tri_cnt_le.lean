-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Tri.cnt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:17:34.490478+00:00
-- url     : https://prove2.me/submissions/48c2e4f5-c5da-4784-8fc5-5ea0f0987581

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_d7.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FrameStabilizerFlagCriterion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Tri
namespace GlobalTheory.CompanionTheory.CFin.Tri
theorem _root_.solution {r : ℕ} (S : Finset (Fin r)) (i : Fin r) : cnt S i ≤ S.card := by
  unfold cnt
  exact_mod_cast Finset.card_filter_le _ _
end GlobalTheory.CompanionTheory.CFin.Tri

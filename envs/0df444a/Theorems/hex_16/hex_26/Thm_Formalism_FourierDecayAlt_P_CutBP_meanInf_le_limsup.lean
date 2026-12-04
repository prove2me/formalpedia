-- Prove2me | Theorems.hex_16.hex_26.Thm_Formalism_FourierDecayAlt_P_CutBP_meanInf_le_limsup
-- name    : Formalism.FourierDecayAlt.P.CutBP.meanInf_le_limsup
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:19:23.332125+00:00
-- url     : https://prove2.me/theorems/162666c7-a9d6-53b0-8577-bb3c53dcaa52
-- title:
--   Cut BP: mean Inf le limsup
-- statement:
--   The Cut BP construction uses the mean Inf le limsup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L15-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L15-L57

import Definitions.hex_e7.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermParts
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_80.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AverageOne
import Definitions.hex_70.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeanBoundsLimits
import Definitions.hex_7f.hex_b5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.crystallineComparison Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal InnerProductSpace
noncomputable section
open Classical

theorem Formalism.FourierDecayAlt.P.CutBP.meanInf_le_limsup {f : ℕ} (Λ : AddSubgroup (V f)) (LIM : (Λ → ℂ) → ℂ) (hL : IsMeanInf Λ LIM)
    (g : Λ → ℂ) (hg : Bdd g) :
    (‖LIM g‖₊ : ℝ≥0∞) ≤
      limsup (fun x : Λ => (‖g x‖₊ : ℝ≥0∞)) (Filter.comap (fun x : Λ => (x : V f)) (atInfAll f)) := by sorry

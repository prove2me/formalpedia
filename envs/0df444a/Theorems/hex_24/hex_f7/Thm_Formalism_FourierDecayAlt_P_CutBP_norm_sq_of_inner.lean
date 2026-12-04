-- Prove2me | Theorems.hex_24.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutBP_norm_sq_of_inner
-- name    : Formalism.FourierDecayAlt.P.CutBP.norm_sq_of_inner
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:19:18.64629+00:00
-- url     : https://prove2.me/theorems/24f74ce8-8504-5d96-8031-bcffb40b08fd
-- title:
--   Cut BP: norm sq of inner
-- statement:
--   The Cut BP construction uses the norm sq of inner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L167-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutGermMean.lean#L167-L174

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
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℕ} {β ε' : ℂ}
  {ut : ℂ → ℂ → H} {bt : ℂ → H} {SS : ℝ}
variable (hG : PBK.GermD s β ε' ({()} : Finset Unit) (fun _ => ut) (fun _ => bt) SS)

theorem Formalism.FourierDecayAlt.P.CutBP.norm_sq_of_inner {v : Lp H 2 (volume : Measure ℂ)} {C : ℝ} (h : ‖⟪v, v⟫_ℂ‖ ≤ C) : ‖v‖ ≤ √C := by sorry

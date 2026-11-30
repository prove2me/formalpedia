-- Prove2me | Theorems.hex_1d.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_norm_eval_le_78424d60b8c1
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_norm_eval_le_78424d60b8c1
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:15:39.891416+00:00
-- url     : https://prove2.me/theorems/1d9aa677-5c13-46a4-96ce-c1ae2a72d31a
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite norm eval le 78424d60b8c1: P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite norm eval le 78424d60b8c1
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite norm eval le 78424d60b8c1 construction uses the P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite norm eval le 78424d60b8c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallFinite.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallFinite.lean#L19-L42

import Mathlib
import Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
import Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_fb.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallFinite
import Theorems.hex_ea.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_norm_eval_le_9573f0ad7b45

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.FSSmallFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_norm_eval_le_78424d60b8c1 (c : MRing ι) (k : ℕ) (hc : IsMultiHomog c (fun _ => k)) (z : (Σ κ, ι κ) → ℂ) :
    ‖eval z (map (Int.castRingHom ℂ) c)‖ ≤
      (∑ μ ∈ c.support, |((c.coeff μ : ℤ) : ℝ)|) * (fsH ι).h z ^ k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FSSmallFinite».«norm_eval_le» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_norm_eval_le_78424d60b8c1

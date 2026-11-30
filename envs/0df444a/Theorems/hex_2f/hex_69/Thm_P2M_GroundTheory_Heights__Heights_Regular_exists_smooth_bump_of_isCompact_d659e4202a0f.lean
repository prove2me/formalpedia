-- Prove2me | Theorems.hex_2f.hex_69.Thm_P2M_GroundTheory_Heights__Heights_Regular_exists_smooth_bump_of_isCompact_d659e4202a0f
-- name    : P2M_GroundTheory_Heights__Heights_Regular_exists_smooth_bump_of_isCompact_d659e4202a0f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:18:52.221467+00:00
-- url     : https://prove2.me/theorems/2f6909d6-27fb-4726-a550-27794987b239
-- title:
--   P2 M Ground Theory Heights  Heights Regular exists smooth bump of is Compact d659e4202a0f: P2 M Ground Theory Heights  Heights Regular exists smooth bump of is Compact d659e4202a0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Regular exists smooth bump of is Compact d659e4202a0f construction uses the P2 M Ground Theory Heights  Heights Regular exists smooth bump of is Compact d659e4202a0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PCutoffs.lean#L18-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Regularisation/PCutoffs.lean#L18-L31

import Mathlib
import Definitions.hex_ef.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Statements
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_e7.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PCutoffs
import Theorems.hex_e6.hex_73.Thm_ReciprocityTheory_AnForm_M_PLAux_chartPush_eq_zero
import Theorems.hex_0e.hex_69.Thm_ReciprocityTheory_AnForm_M_PLAux_contDiffOn_compat
import Theorems.hex_6f.hex_83.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompact_symm_image
import Theorems.hex_36.hex_a8.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_chartPush

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Regular
open Metric Set Filter Topology
open scoped ContDiff Manifold
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas IsCompatChart)
open ReciprocityTheory.AnForm.M.PLAux (chartPush chartPush_eq_zero isCompact_symm_image smooth_chartPush
  contDiffOn_compat)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Regular_exists_smooth_bump_of_isCompact_d659e4202a0f {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K V : Set E} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧ (∀ y ∈ K, g y = 1) ∧
      IsCompact (tsupport g) ∧ tsupport g ⊆ V := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Regular».«exists_smooth_bump_of_isCompact» := P2M_GroundTheory_Heights__Heights_Regular_exists_smooth_bump_of_isCompact_d659e4202a0f

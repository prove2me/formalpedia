-- Prove2me | Theorems.hex_1a.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isWeightedHomogeneous_of_isMultiHomog_e31757bd391b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isWeightedHomogeneous_of_isMultiHomog_e31757bd391b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:40:20.752151+00:00
-- url     : https://prove2.me/theorems/1a60a180-0bbe-54b9-8e34-0c5d6dc21e00
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Weighted Homogeneous of is Multi Homog e31757bd391b: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Weighted Homogeneous of is Multi Homog e31757bd391b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int is Weighted Homogeneous of is Multi Homog e31757bd391b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L18-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L18-L23

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
import Theorems.hex_4b.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegree_isWeightedHomogeneous_of_isMultiHomog_b27d5785f154

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial BlockImageHilb
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullConeDegreeInt
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isWeightedHomogeneous_of_isMultiHomog_e31757bd391b {f : MRing ι} {a : K → ℕ}
    (hf : IsMultiHomog f a) : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegreeInt».«isWeightedHomogeneous_of_isMultiHomog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_isWeightedHomogeneous_of_isMultiHomog_e31757bd391b

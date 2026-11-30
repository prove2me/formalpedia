-- Prove2me | Theorems.hex_00.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_mConeMap_eq_c4221e41c55b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_mConeMap_eq_c4221e41c55b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:43:22.069826+00:00
-- url     : https://prove2.me/theorems/002233b2-be3d-55ae-b3a9-a999e7d70a65
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int m Cone Map eq c4221e41c55b: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int m Cone Map eq c4221e41c55b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int m Cone Map eq c4221e41c55b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int m Cone Map eq c4221e41c55b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L30-L45

import Mathlib
import Definitions.hex_f3.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullConeDegreeInt
import Definitions.hex_7a.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegree
import Definitions.hex_fc.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullConeDegreeInt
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_mConeMap_eq_c4221e41c55b (y : (Σ k, ι k) → Ω) {f : MRing ι} {a : K → ℕ}
    (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight ι) f a) :
    mConeMap y f = MvPolynomial.C (aeval y f) * ∏ k, MvPolynomial.X k ^ a k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegreeInt».«mConeMap_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_mConeMap_eq_c4221e41c55b

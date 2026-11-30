-- Prove2me | Theorems.hex_25.hex_31.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_coeff_mConeMap_97123afab770
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_coeff_mConeMap_97123afab770
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:40:42.665726+00:00
-- url     : https://prove2.me/theorems/25316f69-9282-55ff-8122-339f430ece24
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int coeff m Cone Map 97123afab770: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int coeff m Cone Map 97123afa
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int coeff m Cone Map 97123afab770 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull Cone Degree Int coeff m Cone Map 97123afab770 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullConeDegreeInt.lean#L47-L58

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_coeff_mConeMap_97123afab770 (y : (Σ k, ι k) → Ω) (f : MRing ι) (n : K → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm n) (mConeMap y f) =
      aeval y (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) n f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullConeDegreeInt».«coeff_mConeMap» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullConeDegreeInt_coeff_mConeMap_97123afab770

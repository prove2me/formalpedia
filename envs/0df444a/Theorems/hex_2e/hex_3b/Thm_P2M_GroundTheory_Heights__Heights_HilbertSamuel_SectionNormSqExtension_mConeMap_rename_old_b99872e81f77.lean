-- Prove2me | Theorems.hex_2e.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mConeMap_rename_old_b99872e81f77
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mConeMap_rename_old_b99872e81f77
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T01:15:10.660858+00:00
-- url     : https://prove2.me/theorems/2e3b7bcc-f9c5-59ae-a716-a2c93dacc4cc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension m Cone Map rename old b99872e81f77: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension m Cone Map
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension m Cone Map rename old b99872e81f77 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension m Cone Map rename old b99872e81f77 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L204-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/EventuallyDifferentiableAt.lean#L204-L212

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mConeMap_rename_old_b99872e81f77 (y : (Σ k, ι k) → Ω) {N : ℕ} (v : Fin N → Ω) (F : MRing ι) :
    mConeMap (addBlock y v) (rename (oldEmb ι N) F) = rename Option.some (mConeMap y F) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«mConeMap_rename_old» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_mConeMap_rename_old_b99872e81f77

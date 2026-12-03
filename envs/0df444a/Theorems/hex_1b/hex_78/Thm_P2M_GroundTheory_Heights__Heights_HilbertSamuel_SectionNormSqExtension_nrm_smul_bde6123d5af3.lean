-- Prove2me | Theorems.hex_1b.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_nrm_smul_bde6123d5af3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_nrm_smul_bde6123d5af3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:26:10.892638+00:00
-- url     : https://prove2.me/theorems/1b78175c-5012-530c-989d-dc52624770cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension nrm smul bde6123d5af3: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension nrm smul bde6123d5af3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension nrm smul bde6123d5af3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension nrm smul bde6123d5af3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L165-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L165-L170

import Mathlib
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_nrm_smul_bde6123d5af3 (c : K → ℂ) (x : (Σ k, ι k) → ℂ) (k : K) :
    nrm k (fun p => c p.1 * x p) = ‖c k‖ ^ 2 * nrm k x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«nrm_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_nrm_smul_bde6123d5af3

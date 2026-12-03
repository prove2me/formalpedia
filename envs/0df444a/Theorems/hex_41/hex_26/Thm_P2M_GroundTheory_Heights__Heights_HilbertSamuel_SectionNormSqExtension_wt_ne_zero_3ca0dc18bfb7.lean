-- Prove2me | Theorems.hex_41.hex_26.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:26:09.491332+00:00
-- url     : https://prove2.me/theorems/41261a10-1614-5ff7-be87-7cb641444b3a
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension wt ne zero 3ca0dc18bfb7: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension wt ne zero 3ca0dc18bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension wt ne zero 3ca0dc18bfb7 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension wt ne zero 3ca0dc18bfb7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L139-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/SectionNormSquares/Pointwise.lean#L139-L140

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7 {c : K → ℂ} (hc : ∀ k, c k ≠ 0) (n : K → ℤ) : wt c n ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«wt_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_wt_ne_zero_3ca0dc18bfb7

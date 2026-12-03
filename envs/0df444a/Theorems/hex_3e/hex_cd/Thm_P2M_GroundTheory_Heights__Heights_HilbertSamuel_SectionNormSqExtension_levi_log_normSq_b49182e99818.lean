-- Prove2me | Theorems.hex_3e.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T01:42:28.387814+00:00
-- url     : https://prove2.me/theorems/3ecd7573-46f6-519e-ab5a-9f464efe2a5d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi log norm Sq b49182e99818: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi log norm S
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi log norm Sq b49182e99818 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Norm Sq Extension levi log norm Sq b49182e99818 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L125-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionNormSqExtension.lean#L125-L148

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818 (h₃ : LeviCompHol.Statement) (h₄ : LeviFSInvariant.Statement) {J : Type} [Fintype J]
    {f : (J → ℂ) → ℂ} {x : J → ℂ} (hf : AnalyticAt ℂ f x) (hf0 : f x ≠ 0) (w : J → ℂ) :
    leviForm (fun x' => Real.log (‖f x'‖ ^ 2)) x w = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionNormSqExtension».«levi_log_normSq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818

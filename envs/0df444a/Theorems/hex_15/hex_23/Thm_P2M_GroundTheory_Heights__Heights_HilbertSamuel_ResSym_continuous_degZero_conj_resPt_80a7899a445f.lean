-- Prove2me | Theorems.hex_15.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:56.119561+00:00
-- url     : https://prove2.me/theorems/1523309a-03dd-57cf-ad20-983134a835b0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous deg Zero conj res Pt 80a7899a445f: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous deg Zero conj res Pt 80a7
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous deg Zero conj res Pt 80a7899a445f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym continuous deg Zero conj res Pt 80a7899a445f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L209-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymMeasure.lean#L209-L214

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_8d.hex_fb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ABridgeSt
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f (d : HSMDatum D Ω κ) {β : Type*} [TopologicalSpace β]
    {g : (Ix κ → ℂ) → β} (hgc : ContinuousOn g {0}ᶜ) (hg : ∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) :
    Continuous fun y => g (conjPt (resPt d y)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«continuous_degZero_conj_resPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuous_degZero_conj_resPt_80a7899a445f

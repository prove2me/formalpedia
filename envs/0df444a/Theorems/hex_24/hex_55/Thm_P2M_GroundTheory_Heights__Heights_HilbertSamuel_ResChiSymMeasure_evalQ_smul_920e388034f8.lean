-- Prove2me | Theorems.hex_24.hex_55.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_evalQ_smul_920e388034f8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_evalQ_smul_920e388034f8
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:21.278132+00:00
-- url     : https://prove2.me/theorems/24551da9-dcec-5926-a231-24c40674c6c2
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval Q smul 920e388034f8: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval Q smul 920e388034f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval Q smul 920e388034f8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure eval Q smul 920e388034f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L28-L33

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_evalQ_smul_920e388034f8 {b : MvPolynomial (Ix κ) ℚ} {n : ℕ}
    (hb : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b = map (Int.castRingHom ℚ) f) (c : ℂ)
    (z : Ix κ → ℂ) :
    eval (c • z) (map (algebraMap ℚ ℂ) b) = c ^ n * eval z (map (algebraMap ℚ ℂ) b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSymMeasure».«evalQ_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_evalQ_smul_920e388034f8

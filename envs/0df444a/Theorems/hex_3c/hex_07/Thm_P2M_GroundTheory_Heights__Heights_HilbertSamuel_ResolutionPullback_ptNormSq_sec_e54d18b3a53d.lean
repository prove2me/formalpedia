-- Prove2me | Theorems.hex_3c.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_ptNormSq_sec_e54d18b3a53d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_ptNormSq_sec_e54d18b3a53d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:25.709134+00:00
-- url     : https://prove2.me/theorems/3c07eef9-5403-5f00-b2f4-46e897c556ae
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback pt Norm Sq sec e54d18b3a53d: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback pt Norm Sq sec e54d18b3a53d
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback pt Norm Sq sec e54d18b3a53d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback pt Norm Sq sec e54d18b3a53d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L324-L337
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L324-L337

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω] (d : HSMBlockDatum D K ι Ω)
variable {m : ℕ} (pt : Fin m → d.R.X) (hcov : ∀ x, ∃ i, x ∈ nbhd d (pt i))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_ptNormSq_sec_e54d18b3a53d {n : ℕ} {f : MRing ι} (hf : IsMultiHomog f (blockDeg d.k₀ n)) (x : d.R.X) :
    ptNormSq (weight d pt hcov) n (sec d pt hcov f) x =
      (‖eval (blockPt d x) (map (Int.castRingHom ℂ) f)‖ / d.A.h (blockPt d x) ^ n) ^ 2 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«ptNormSq_sec» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_ptNormSq_sec_e54d18b3a53d

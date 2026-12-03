-- Prove2me | Theorems.hex_33.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_aeval_vdeg_indep_12f0d014a4df
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_aeval_vdeg_indep_12f0d014a4df
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:12.710685+00:00
-- url     : https://prove2.me/theorems/33ba682e-88b4-544a-8803-be3303bc58ea
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage aeval vdeg indep 12f0d014a4df: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage aeval vdeg indep 12f0d014
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage aeval vdeg indep 12f0d014a4df construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage aeval vdeg indep 12f0d014a4df property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L66-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L66-L79

import Mathlib
import Definitions.hex_b7.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutPreimage
import Definitions.hex_4e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutLiesOver
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_8b.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwistedDualGensExpress
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutPreimage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor SegreFlagCutChartSection
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutPreimage
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_aeval_vdeg_indep_12f0d014a4df (y : (Σ k, ι k) → Ω) (e e' : Module.Basis (Fin N) Ω E)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (t t' : Fin N → Φ)
    {U : MRing (bundleIdx (bundleIdx ι M) M') O} {α : K → ℕ} (hU : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog U (vdeg α)) :
    aeval (pairProjCoord y e φ φ' t) U = aeval (pairProjCoord y e' φ φ' t') U := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutPreimage».«aeval_vdeg_indep» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_aeval_vdeg_indep_12f0d014a4df

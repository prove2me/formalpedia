-- Prove2me | Theorems.hex_03.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_express_family_98f6b81500e5
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_express_family_98f6b81500e5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:12.680156+00:00
-- url     : https://prove2.me/theorems/03b5cb5c-b3c5-545c-9685-ae3bb79f361b
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage express family 98f6b81500e5: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage express family 98f6b81500e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage express family 98f6b81500e5 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage express family 98f6b81500e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L81-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L81-L139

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_express_family_98f6b81500e5 (y : (Σ k, ι k) → Ω) (w : Module.Basis (Fin N) Ω E)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (c : ∀ k, ι k)
    (hc : segreVec y c ≠ 0) (ϖ : O) {J L : ℕ} (ψ : Fin L → Module.Dual Ω E) (χ : Fin J → Module.Dual Ω E)
    (a a' : K → ℤ) (n : ℕ) (r : Fin J → Fin L → Ω) (hr : ∀ i l, r i l ∈ chartRing O (segreVec y) c)
    (h : ∀ i, algebraMap O Ω ϖ ^ n • χ i = ∑ l, (r i l * ∏ k, y ⟨k, c k⟩ ^ (a' k - a k)) • ψ l) :
    ∃ (bG bH : K → ℕ) (G : Fin J → Fin L → MRing (bundleIdx (bundleIdx ι M) M') O),
      (∀ i l, _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (G i l) (vdeg bG)) ∧ (∀ k, (bG k : ℤ) - bH k = a' k - a k) ∧
      ∀ (s : Fin N → Φ) (i : Fin J),
        aeval (pairProjCoord y w φ φ' s) (C (ϖ ^ n) * chartMonoZ O M M' c bH) * genVal w s (χ i) =
          ∑ l, aeval (pairProjCoord y w φ φ' s) (G i l) * genVal w s (ψ l) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutPreimage».«express_family» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_express_family_98f6b81500e5

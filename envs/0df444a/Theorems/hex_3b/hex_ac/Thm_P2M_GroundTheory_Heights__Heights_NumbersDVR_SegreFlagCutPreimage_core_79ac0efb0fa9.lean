-- Prove2me | Theorems.hex_3b.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T02:27:12.632614+00:00
-- url     : https://prove2.me/theorems/3bacca49-4af9-5693-82b0-7992ad4d7651
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage core 79ac0efb0fa9: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage core 79ac0efb0fa9
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage core 79ac0efb0fa9 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Preimage core 79ac0efb0fa9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L173-L284
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutPreimage.lean#L173-L284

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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {O : Type} [CommRing O]
  {M M' : ℕ}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9 {Φ : Type} [Field Φ] [Algebra O Φ] (P Q : (Σ o, bundleIdx (bundleIdx ι M) M' o) → Φ)
    (L : Fin M → MRing (bundleIdx (bundleIdx ι M) M') O) (H : MRing (bundleIdx (bundleIdx ι M) M') O)
    (δ : Option (Option K) → ℕ) (hδ : δ (some none) = 0) (hL : ∀ i, _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog (L i) δ)
    (hQ : ∀ i, aeval Q (L i) = aeval Q H * Q ⟨some none, i⟩) (i₀ : Fin M)
    (hrel : ∀ i, L i₀ * X ⟨some none, i⟩ - X ⟨some none, i₀⟩ * L i ∈ pointIdeal O P) :
    ∀ q ∈ pointIdeal O Q, ∃ n : ℕ, L i₀ ^ n * q ∈ pointIdeal O P ⊔
      (pointIdeal O (fun p => Q (FieldNumbers.blockIncl secondFactorBlocks (bundleIdx (bundleIdx ι M) M') p))).map
        (rename (FieldNumbers.blockIncl secondFactorBlocks (bundleIdx (bundleIdx ι M) M'))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutPreimage».«core» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutPreimage_core_79ac0efb0fa9

-- Prove2me | Theorems.hex_2a.hex_23.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:05:34.618569+00:00
-- url     : https://prove2.me/theorems/2a23f4de-f9df-5095-a8ca-aec1ed317fed
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms chart pair be2e5f6a169d: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms chart pair be2e5f6a169d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms chart pair be2e5f6a169d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms chart pair be2e5f6a169d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L248-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L248-L323

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d (y : (Σ k, ι k) → Ω) (B' : ChartBundle O (segreVec y) N E)
    (w w' e : Module.Basis (Fin N) Ω E) (x' : Fin N → K → ℤ) (hfl' : IsFlagFrame y B' w' x')
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (a₀' : K → ℤ)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (hφ' : IsTwistedDualGens y B' a₀' φ')
    (t : Fin N → Φ) (k : ℕ) (hk : k < N) (c : ∀ k, ι k) :
    ∃ bH : K → ℕ, segreVec y c ≠ 0 → ∀ β : K → ℕ, (∀ j, bH j ≤ β j) →
      ∃ s : MRing (bundleIdx (bundleIdx ι M) M') O,
        _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog s (Pi.single none 1 + vdeg (fun j => (β j + (x' ⟨k, hk⟩ j - a₀' j)).toNat)) ∧
        aeval (flagClosurePt y w e φ φ' t (k + 1)) s =
          flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ *
            aeval (flagClosurePt y w e φ φ' t (k + 1)) (chartMonoZ O M M' c β) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutForms».«chart_pair» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_chart_pair_be2e5f6a169d

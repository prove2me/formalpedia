-- Prove2me | Theorems.hex_26.hex_91.Thm_GlobalTheory_UnfoldNormal_aedisjoint_pairGroup_smul_shear_image
-- name    : GlobalTheory.UnfoldNormal.aedisjoint_pairGroup_smul_shear_image
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T21:24:33.374186+00:00
-- url     : https://prove2.me/theorems/26919aad-c70d-4673-bb4f-9921570cbe39
-- title:
--   Unfold Normal: aedisjoint pair Group smul shear image
-- statement:
--   The Unfold Normal construction uses the aedisjoint pair Group smul shear image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AedisjointPairGroupSmulShearedDomain.lean#L8-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AedisjointPairGroupSmulShearedDomain.lean#L8-L74

import Mathlib
import Definitions.hex_11.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NullMeasurableSetShearImage
import Definitions.hex_ba.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AedisjointPairGroupSmulShearedDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Function
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldNormal

theorem GlobalTheory.UnfoldNormal.aedisjoint_pairGroup_smul_shear_image : ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H], ∀ (ν : Measure H) [ν.IsHaarMeasure] (Γ N : Subgroup H), Countable Γ → IsClosed (N : Set H) → ∀ (hN : ∀ γ ∈ Γ, ∀ n ∈ N, γ * n * γ⁻¹ ∈ N) (κ : Measure N) (𝓝 : Set N), κ.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf N) 𝓝 κ → (∀ (γ : H) (hγ : γ ∈ Γ), κ.map (fun n : N => (⟨γ * n * γ⁻¹, hN γ hγ n n.2⟩ : N)) = κ) → ∀ 𝓕 : Set H, IsFundamentalDomain Γ 𝓕 ν → Pairwise (AEDisjoint ((κ.prod ν).map (GlobalTheory.UnfoldNormal.shear N)) on fun g : GlobalTheory.UnfoldNormal.pairGroup Γ N hN => g • (GlobalTheory.UnfoldNormal.shear N '' (𝓝 ×ˢ 𝓕))) := by sorry

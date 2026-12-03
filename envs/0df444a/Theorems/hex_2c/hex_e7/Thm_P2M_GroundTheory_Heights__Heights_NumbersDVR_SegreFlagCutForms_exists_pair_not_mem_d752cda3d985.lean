-- Prove2me | Theorems.hex_2c.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:05:37.662264+00:00
-- url     : https://prove2.me/theorems/2ce744e8-cc32-5c76-a0c3-31f759494287
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists pair not mem d752cda3d985: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists pair not mem d752cda3
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists pair not mem d752cda3d985 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Cut Forms exists pair not mem d752cda3d985 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L140-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutForms.lean#L140-L183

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985 {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Infinite R]
    (G : Set (A × A)) (h0 : (0 : A × A) ∈ G) (hG : ∀ p ∈ G, ∀ q ∈ G, ∀ t : R, p + t • q ∈ G)
    (T : Finset (Ideal A))
    (hT : ∀ Q ∈ T, Q.IsPrime ∧ (∀ a : R, algebraMap R A a ∈ Q → a = 0) ∧ ∃ p ∈ G, p.2 ∉ Q) :
    ∃ p ∈ G, ∀ Q ∈ T, p.2 ∉ Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagCutForms».«exists_pair_not_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_pair_not_mem_d752cda3d985

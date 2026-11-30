-- Prove2me | Theorems.hex_41.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_eq_zero_of_mem_satIdeal_model_38e66614b9b0
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_eq_zero_of_mem_satIdeal_model_38e66614b9b0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:30.952519+00:00
-- url     : https://prove2.me/theorems/415e9464-55b6-57ae-a0b8-f9603ca07a6f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval eq zero of mem sat Ideal model 38e66614b9b0: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval eq zero of mem sat Ideal model 38e66614b9b0 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization aeval eq zero of mem sat Ideal model 38e66614b9b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L118-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/AevalEqZeroOfMemSatIdealModel.lean#L118-L128

import Mathlib
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_a0.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AevalEqZeroOfMemSatIdealModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver mIdealOver)
open ReciprocityTheory.ChartRestriction.G.Geo (MRingOver IsMultiHomog)
noncomputable section
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [Algebra S Ω] {y : (Σ k, ι k) → Ω} {k₀ : K} {N : ℕ} {e : ι k₀ ≃ Fin (N + 1)}
  {J : Ideal (MRingOver S ι)}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_eq_zero_of_mem_satIdeal_model_38e66614b9b0 [DecidableEq K] {f : Kleiman.Poly S N} {n : ℕ}
    (hf : f.IsHomogeneous n) (hmem : f ∈ satIdeal S y k₀ e (mIdealOver S y)) {d : ∀ k, ι k}
    (hd : ∀ k, y ⟨k, d k⟩ ≠ 0) : aeval (baseVec y k₀ e) f = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«aeval_eq_zero_of_mem_satIdeal_model» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_aeval_eq_zero_of_mem_satIdeal_model_38e66614b9b0

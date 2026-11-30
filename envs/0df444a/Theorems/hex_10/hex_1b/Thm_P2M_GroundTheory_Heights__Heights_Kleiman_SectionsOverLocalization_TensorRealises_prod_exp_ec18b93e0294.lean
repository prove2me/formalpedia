-- Prove2me | Theorems.hex_10.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_TensorRealises_prod_exp_ec18b93e0294
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_TensorRealises_prod_exp_ec18b93e0294
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:25.233396+00:00
-- url     : https://prove2.me/theorems/101b223c-7010-5a6c-8a1b-9a798049b7ec
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Tensor Realises prod exp ec18b93e0294: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Tensor Realises pro
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Tensor Realises prod exp ec18b93e0294 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Tensor Realises prod exp ec18b93e0294 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdExp.lean#L16-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ProdExp.lean#L16-L33

import Mathlib
import Definitions.hex_49.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastFurther
import Definitions.hex_db.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistModNatMul
import Definitions.hex_2b.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ProdExp
import Theorems.hex_23.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_PowRealises_prod_exp_7ea969170785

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
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
variable {Ω : Type} [Field Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_TensorRealises_prod_exp_ec18b93e0294 (y : (Σ k, ι k) → Ω) (k₀ : K) (β β' : K → ℤ) (c d : ℤ)
    (cc : ∀ k, ι k) (hc : ∀ k, y ⟨k, cc k⟩ ≠ 0) :
    y ⟨k₀, cc k₀⟩ ^ (-d) * ((∏ k, y ⟨k, cc k⟩ ^ (-(β + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k)) *
        ∏ k, y ⟨k, cc k⟩ ^ (-(β' + c • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k)) =
      ∏ k, y ⟨k, cc k⟩ ^ (-(β + β' + (2 * c + d) • IndefiniteRowSideFullHecke.Kleiman2.baseDeg k₀) k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«TensorRealises».«prod_exp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_TensorRealises_prod_exp_ec18b93e0294

-- Prove2me | Theorems.hex_47.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_vals_of_6b06385efd8b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_vals_of_6b06385efd8b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:43:24.95779+00:00
-- url     : https://prove2.me/theorems/478df9fb-e55c-59b6-9591-2d68a36ead24
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem vals of 6b06385efd8b: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem vals of
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem vals of 6b06385efd8b construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mem vals of 6b06385efd8b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L80-L83

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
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
open MvPolynomial Filter
open scoped Pointwise
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.SegreNum
variable {F : Type} [Field F] {K : Type} [DecidableEq K] {ι : K → Type} {Ω : Type} [Field Ω]
  [Algebra F Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_vals_of_6b06385efd8b (y : (Σ k, ι k) → Ω) {d : K → ℕ} {a : (Σ k, ι k) →₀ ℕ}
    (ha : Finsupp.weight (NumbersDVR.blockWeight ι) a = d) : aeval y (monomial a (1 : F)) ∈ vals F y d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«mem_vals_of» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mem_vals_of_6b06385efd8b

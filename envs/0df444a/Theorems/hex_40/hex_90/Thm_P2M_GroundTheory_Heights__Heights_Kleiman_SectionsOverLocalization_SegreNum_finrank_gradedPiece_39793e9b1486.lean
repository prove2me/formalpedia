-- Prove2me | Theorems.hex_40.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_finrank_gradedPiece_39793e9b1486
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_finrank_gradedPiece_39793e9b1486
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:02.728859+00:00
-- url     : https://prove2.me/theorems/40902ad6-11f4-5c3a-98f0-5dcab2b0785d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num finrank graded Piece 39793e9b1486: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num fin
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num finrank graded Piece 39793e9b1486 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num finrank graded Piece 39793e9b1486 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L215-L233
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L215-L233

import Mathlib
import Definitions.hex_a3.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTailExtra
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_12.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsNeZeroOfWeight
import Theorems.hex_42.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_finrank_gradedPiece_348cd7d65ded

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_finrank_gradedPiece_39793e9b1486 [Fintype K] (y : (Σ k, ι k) → Ω) (d : K → ℕ) :
    Module.finrank F (NumbersDVR.gradedPiece (mIdealOver F y) d) = Module.finrank F (vals F y d) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«finrank_gradedPiece» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_finrank_gradedPiece_39793e9b1486

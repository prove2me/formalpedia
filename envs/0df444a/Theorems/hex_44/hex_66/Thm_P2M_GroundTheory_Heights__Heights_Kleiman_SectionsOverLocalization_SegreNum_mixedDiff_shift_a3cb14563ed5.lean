-- Prove2me | Theorems.hex_44.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:32:46.314254+00:00
-- url     : https://prove2.me/theorems/44669c2b-2879-5140-8e3f-46da9db0b030
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mixed Diff shift a3cb14563ed5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mixed D
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mixed Diff shift a3cb14563ed5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Segre Num mixed Diff shift a3cb14563ed5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L262-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsNeZeroOfWeight.lean#L262-L282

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
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5 {n : ℕ} (μs : Fin n → K → ℤ) (h : (K → ℤ) → ℤ) :
    NumbersDVR.mixedDiff (fun j => IndefiniteRowSideFullHecke.Kleiman2.pullDeg (K₁ := Unit) (μs j)) (fun D => h (shiftDeg D)) =
      fun D => NumbersDVR.mixedDiff μs h (shiftDeg D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«SegreNum».«mixedDiff_shift» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_SegreNum_mixedDiff_shift_a3cb14563ed5

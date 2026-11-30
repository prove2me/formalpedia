-- Prove2me | Theorems.hex_0b.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:29.711121+00:00
-- url     : https://prove2.me/theorems/0b88e67a-85b7-56fb-b2b0-85695e04a4c7
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim range comp add one le dab3f4ce0ceb: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Kr
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim range comp add one le dab3f4ce0ceb construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization ring Krull Dim range comp add one le dab3f4ce0ceb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RingKrullDimRangeCompAddOneLe.lean#L27-L42

import Mathlib
import Definitions.hex_a3.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTail
import Definitions.hex_3a.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDegZeroLocalRing
import Definitions.hex_b6.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RingKrullDimRangeCompAddOneLe
import Theorems.hex_80.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ringKrullDim_eq_of_relDim_2d6e7bcb477f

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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver chartRingOver mConeMapOver)
open GroundTheory.Heights₂.Heights.FieldNumbers (relDim ringKrullDim_eq_of_relDim)
noncomputable section
variable {F A T T' : Type*} [CommRing F] [CommRing A] [CommRing T] [CommRing T'] [Algebra F A] [Algebra F T]
  [Algebra F T']

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb [IsDomain T] (φ : A →ₐ[F] T) (ψ : T →ₐ[F] T') (a : A)
    (ha : φ a ≠ 0) (hψ : ψ (φ a) = 0) :
    ringKrullDim (ψ.comp φ).range + 1 ≤ ringKrullDim φ.range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«ringKrullDim_range_comp_add_one_le» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_ringKrullDim_range_comp_add_one_le_dab3f4ce0ceb

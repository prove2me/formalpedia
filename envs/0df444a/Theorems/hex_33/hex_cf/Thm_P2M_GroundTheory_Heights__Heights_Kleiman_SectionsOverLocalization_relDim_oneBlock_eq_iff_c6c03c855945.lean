-- Prove2me | Theorems.hex_33.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_oneBlock_eq_iff_c6c03c855945
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_oneBlock_eq_iff_c6c03c855945
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:33:54.448423+00:00
-- url     : https://prove2.me/theorems/33cfd54b-d9be-5402-9b95-ad78a4db55d2
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim one Block eq iff c6c03c855945: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim one Block e
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim one Block eq iff c6c03c855945 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization rel Dim one Block eq iff c6c03c855945 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L74-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L74-L77

import Mathlib
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver secOver secMOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
variable {κ : Type} [Fintype κ]
omit [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_oneBlock_eq_iff_c6c03c855945 (P : Ideal (MvPolynomial (Σ _ : Unit, κ) F)) (e : ℕ) :
    FieldNumbers.relDim P = ((e : ℕ) : WithBot (WithTop ℤ)) ↔
      ringKrullDim (MvPolynomial (Σ _ : Unit, κ) F ⧸ P) = ((e + 1 : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«relDim_oneBlock_eq_iff» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_relDim_oneBlock_eq_iff_c6c03c855945

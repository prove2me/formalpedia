-- Prove2me | Theorems.hex_32.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_exists_form_of_mem_chartRingOver_6add5c5ddd2e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_exists_form_of_mem_chartRingOver_6add5c5ddd2e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:32:14.39139+00:00
-- url     : https://prove2.me/theorems/3243e2af-ee93-52ea-b455-ca9244ca8151
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub exists form of mem chart Ring Over 6add5c5ddd2e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization R
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub exists form of mem chart Ring Over 6add5c5ddd2e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Row Sub exists form of mem chart Ring Over 6add5c5ddd2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L82-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsFormOfMemChartRingOver.lean#L82-L118

import Mathlib
import Definitions.hex_42.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsSideMore
import Definitions.hex_f5.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsFormOfMemChartRingOver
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {S : Type} [CommRing S] {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_exists_form_of_mem_chartRingOver_6add5c5ddd2e (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {z : Ω} (hz : z ∈ ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH.chartRingOver S y c) :
    ∃ (m : K → ℕ) (h : MRingOver S ι), IsMultiHomog h m ∧ z = aeval y h / ∏ k, y ⟨k, c k⟩ ^ m k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«RowSub».«exists_form_of_mem_chartRingOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_RowSub_exists_form_of_mem_chartRingOver_6add5c5ddd2e

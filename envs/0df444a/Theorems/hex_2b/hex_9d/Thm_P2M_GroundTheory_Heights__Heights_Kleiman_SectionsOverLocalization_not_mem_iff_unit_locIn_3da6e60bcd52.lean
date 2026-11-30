-- Prove2me | Theorems.hex_2b.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_iff_unit_locIn_3da6e60bcd52
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_iff_unit_locIn_3da6e60bcd52
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:34:23.966305+00:00
-- url     : https://prove2.me/theorems/2b9dbfb0-3748-5dc0-b7c7-d462affee4d3
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem iff unit loc In 3da6e60bcd52: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem iff unit loc
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem iff unit loc In 3da6e60bcd52 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization not mem iff unit loc In 3da6e60bcd52 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L19-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean#L19-L34

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
import Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_iff_unit_locIn_3da6e60bcd52 {A : Subalgebra S Ω} {p : Ideal A} [hp : p.IsPrime] (a : A) :
    a ∉ p ↔ (a : Ω) ≠ 0 ∧ (a : Ω)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«not_mem_iff_unit_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_iff_unit_locIn_3da6e60bcd52

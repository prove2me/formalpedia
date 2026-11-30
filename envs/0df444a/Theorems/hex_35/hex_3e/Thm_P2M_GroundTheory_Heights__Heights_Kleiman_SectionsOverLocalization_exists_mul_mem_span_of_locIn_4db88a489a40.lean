-- Prove2me | Theorems.hex_35.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:34:49.86733+00:00
-- url     : https://prove2.me/theorems/353e5c81-a1e1-5a86-88f8-2df171594b59
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem span of loc In 4db88a489a40: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem span of loc In 4db88a489a40 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem span of loc In 4db88a489a40 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L54-L65

import Mathlib
import Definitions.hex_2c.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PBundlePair
import Definitions.hex_ba.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockBase
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_b8.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PChartSecGen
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40 (A : Subalgebra S Ω) (p : Ideal A) [p.IsPrime] {n : ℕ}
    (ζ η : Fin n → Ω) (hζ : ∀ j, ζ j ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p) :
    ∃ b : A, b ∉ p ∧ (b : Ω) * ∑ j, ζ j * η j ∈ Submodule.span A (Set.range η) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_mul_mem_span_of_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_span_of_locIn_4db88a489a40

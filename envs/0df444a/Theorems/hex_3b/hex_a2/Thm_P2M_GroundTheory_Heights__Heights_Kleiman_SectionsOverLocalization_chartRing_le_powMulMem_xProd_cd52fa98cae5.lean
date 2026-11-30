-- Prove2me | Theorems.hex_3b.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:33:38.875914+00:00
-- url     : https://prove2.me/theorems/3ba2fbe8-d2b2-5e12-bb26-fb9b21d6af29
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pow Mul Mem x Prod cd52fa98cae5: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pow Mul Mem x Prod cd52fa98cae5 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization chart Ring le pow Mul Mem x Prod cd52fa98cae5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L110-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PChartSecGen.lean#L110-L128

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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ} {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5 (I : Kleiman.Chart x) {i : Fin (N + 1)} (hi : i ∈ I.1) :
    Kleiman.chartRing S x I ≤ powMulMem (ReciprocityTheory.ChartRestriction.G.Geo.chartRing S x i)
      (Kleiman.xProd I / x i ^ I.1.card) (xProd_div_pow_mem I i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«chartRing_le_powMulMem_xProd» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRing_le_powMulMem_xProd_cd52fa98cae5

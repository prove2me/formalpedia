-- Prove2me | Theorems.hex_0d.hex_6f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pvs_core4
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_core4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:03:25.903818+00:00
-- url     : https://prove2.me/theorems/0d6f8585-8d2b-51fd-a874-4020eaec274d
-- title:
--   Etale Weight Gaps: pvs core4
-- statement:
--   The Etale Weight Gaps construction uses the pvs core4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LiftIndexPowFourLeDegree.lean#L141-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/LiftIndexPowFourLeDegree.lean#L141-L285

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pvs_core4 (A E Cd Q R δ lδ d D T c g₀ G PH Prw Pη Pd PO PD PQ RR L κ F' f r SS PP C k b m δ₂ q DF ρ ρ' : ℝ)
    (hR : 0 ≤ R) (hRδ : R * δ ≤ d) (hδ : 0 ≤ δ) (hlδ0 : 0 ≤ lδ) (hlδ : lδ ≤ Pd) (hD : 1 ≤ D) (hT : 1 ≤ T)
    (hG : 0 ≤ G) (hPrw : 1 / 2 ≤ Prw) (hPrwH : Prw ≤ PH) (hPη : 0 ≤ Pη) (hL : 0 ≤ L) (hκ : 0 ≤ κ)
    (hf : 1 ≤ f) (hk : 1 ≤ k) (hm : 1 ≤ m) (hmk : m ≤ k) (hb : 0 < b) (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ ≤ 1) (hq : 0 < q)
    (hRR : 1 ≤ RR) (hg : 1 ≤ g₀) (hρ'0 : 0 ≤ ρ')
    (h1 : 2 * A ≤ δ * lδ + 2 * SS + 8 / 3 * D * (D + 4) * δ * Prw * L
      + 2 * (D + 4) * (D + 1) * δ * (2 * G + 6 * PH) * L)
    (h2 : 2 * E ≤ T * c * (g₀ * ((D + 1) * δ * (2 * G + 6 * PH) * L + 4 / 3 * D * δ * Prw * L) + δ * Pη))
    (hSS : SS ≤ δ * (G * F')) (hF : F' ≤ (D + 2) * L + 5 * f * r ^ 2 * T) (hS2 : T * L ≤ 2 * κ)
    (hdeep : Cd ≤ ρ * (PD * κ)) (hquot : Q ≤ ρ' * PQ * κ)
    (hρ : ρ ≤ ρ' + 22 * D ^ 2 * d / T) (hρ' : ρ' ≤ 22 * D ^ 2 * d / T)
    (h25P : (2 * G + 6 * PH + Prw) * 25 ≤ PP) (hPηP : Pη ≤ PP) (hPDP : PD ≤ PP)
    (hPD : 3 / 2 * (Pd + PO) ≤ PD) (hPO : 19 * (f * r ^ 2) ≤ PO)
    (hP1 : 60 * G + 180 * PH + 44 * PD + 22 * PQ ≤ PP ^ 2 * D)
    (hCK : 4 * C ≤ PP ^ 2 * f) (hS1 : κ ≤ C * k * f * b) (hbκ : b ≤ κ)
    (hS5 : PP ^ 3 * T ^ 2 ≤ b) (hT3 : PP ^ 4 * D ^ 3 * k * f / (m * δ₂) ≤ T)
    (hc : c = RR * PP * DF ^ 2 / q) (hTc : T * c * g₀ ≤ 1) (hql : RR ^ 4 * PP ^ 3 * DF ^ 2 ≤ q) :
    R * (A + E) + Cd + Q ≤ d * f * m * b * δ₂ := by sorry

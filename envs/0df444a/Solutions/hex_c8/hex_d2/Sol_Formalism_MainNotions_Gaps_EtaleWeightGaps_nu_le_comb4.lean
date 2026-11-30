-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.EtaleWeightGaps.nu_le_comb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:55:50.586044+00:00
-- url     : https://prove2.me/submissions/8adf77bc-5609-4270-82ab-5758bc471e2f

import Definitions.hex_a2.hex_10.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_CombBound4Of
import Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
import Definitions.hex_b0.hex_cc.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroSplitOfLocalAndSum
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_81.hex_2d.Def_Formalism_LocalRingCardinality_FourthPowerRankLeNF
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Theorems.hex_d0.hex_38.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_vEt_nonneg_comb4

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
variable {j : ℕ} {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData X ka wL wF}
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
theorem _root_.solution {S : Scal B} {c : ℝ} {nus : HeightOneSpectrum (𝓞 B.KO) → ℝ} {Qf : ∀ la, LocalPointData G la}
    (hj : j < D.R.m) (hB : CombBound4 G Qf S c nus) (la : HeightOneSpectrum (𝓞 B.KO)) (hTie : (Qf la).InTie S) (ζ : PtsG G la) :
    (Qf la).nu S ζ ≤ nus la + max 0 c * vEt (Qf la) ζ := by
  have hv := vEt_nonneg_comb4 hB la ζ
  have hm : c * vEt (Qf la) ζ ≤ max 0 c * vEt (Qf la) ζ := mul_le_mul_of_nonneg_right (le_max_right _ _) hv
  have h1 := (hB la ζ).2 ((hTie ζ).2.2.1 hj)
  rw [← EReal.coe_toReal (hTie ζ).1 (hTie ζ).2.1, EReal.coe_le_coe_iff] at h1
  have h2 : c / (2 * (G.iet : ℝ)) * (X.vAt la ((Qf la).y ζ) (X.inc _ G.et)).toReal = c * vEt (Qf la) ζ := by
    unfold vEt
    rw [if_pos hj]
    ring
  rw [h2] at h1
  unfold LocalPointData.nu
  linarith
end Formalism.MainNotions.Gaps.EtaleWeightGaps

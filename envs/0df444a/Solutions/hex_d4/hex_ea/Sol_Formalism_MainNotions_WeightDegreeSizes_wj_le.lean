-- Prove2me | solution 1 for Formalism.MainNotions.WeightDegreeSizes.wj_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:25.623805+00:00
-- url     : https://prove2.me/submissions/2f832f5c-706b-4e86-b7b3-f8c1362f2f67

import Mathlib
import Definitions.hex_d3.hex_01.Def_Formalism_SharpRestriction_Divisibility_ZetaProductPairs
import Definitions.hex_15.hex_cd.Def_Formalism_SharpRestriction_Divisibility_InnerProductFormulaField
import Definitions.hex_36.hex_d8.Def_Formalism_SharpRestriction_Divisibility_AbsolutelyIrreducibleSpan
import Definitions.hex_e2.hex_68.Def_Formalism_SharpRestriction_Divisibility_JumpSets
import Definitions.hex_39.hex_7e.Def_Formalism_SharpRestriction_Divisibility_LiftErrorLocal
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_26.hex_53.Def_Formalism_SharpRestriction_Divisibility_FamilyThetaDenominatorValues
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_aa.hex_52.Def_Formalism_LocalRingCardinality_DataDIV
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_7a.hex_4a.Def_Formalism_LocalRingCardinality_DataErr
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_17.hex_4c.Def_Formalism_SharpRestriction_Divisibility_WeightDegreeSizes
import Theorems.hex_97.hex_dc.Thm_Formalism_MainNotions_WeightDegreeSizes_x_pos
import Theorems.hex_7a.hex_b7.Thm_Formalism_MainNotions_WeightDegreeSizes_b_pos
import Theorems.hex_eb.hex_17.Thm_Formalism_MainNotions_WeightDegreeSizes_two_le_b
import Theorems.hex_d3.hex_cb.Thm_P2M_Formalism_MainNotions_WeightDegreeSizes_b__le_e2cbde472049
import Theorems.hex_94.hex_3c.Thm_Formalism_MainNotions_WeightDegreeSizes_eta_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WeightDegreeSizes
open Formalism.BasicNotions Formalism.BasicNotions.DV
variable (D : D7)
namespace Formalism.MainNotions.WeightDegreeSizes
theorem _root_.solution (L : SizeData₂ D) (hE : Formalism.MainNotions.SizeEta L) (hS : Formalism.MainNotions.SizeLstar L) (hB : Formalism.MainNotions.SizeBot L)
    (hR : Formalism.MainNotions.SizeRho L) (hLa : Formalism.MainNotions.SizeLa L) (j : ℕ) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (τ : D.what₂.Tau) : wj D j τ ≤ 2 * L.sc.b := by
  classical
  have hb := two_le_b D L
  have he := eta_le D L hE
  have hb' := b'_le D L hS
  have hx := x_pos D L
  have hb'0 : 0 ≤ L.sc.b' := by
    unfold Scale.b' Scale.a Scale.X'
    have := b_pos D L
    positivity
  by_cases hth : (D.eTau τ : D.R.GG) ∈ D.host.thickPlaces
  · have := (L.win_thick j h1 h2 τ hth).2
    linarith
  by_cases htp : (D.eTau τ : D.R.GG) ∈ D.host.topPlaces
  · unfold Host.topPlaces at htp
    obtain ⟨t, ht, hte⟩ := Finset.mem_image.1 htp
    have h3 := (L.win_top j h1 h2 τ ⟨t, ht⟩ hte.symm).2
    have h4 := hB ⟨t, ht⟩
    have hk : (0 : ℝ) < (D.R.k : ℝ) := by
      have := D.R.m_add_three_le_k
      exact_mod_cast (by omega : 0 < D.R.k)
    have hLa0 : 0 ≤ L.LaG := le_trans (Real.rpow_nonneg hx.le _) hLa.1
    have hlx : 0 ≤ Real.log L.sc.x := Real.log_nonneg L.sc.one_lt_alt.le
    have t2 : 0 ≤ L.sc.x ^ Formalism.MainNotions.szTh L * Real.log L.sc.x * L.LaG / D.R.k := by positivity
    have t3 : L.sc.x ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos L.sc.one_lt_alt.le (by norm_num)
    have h5 : 4 * (Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) ≤ 1 := by
      have e : 4 * Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k =
          4 * (Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) := by ring
      have := hR
      unfold Formalism.MainNotions.SizeRho at this
      rw [e] at this
      linarith
    have h6 : L.sc.b' / L.sc.x ≤ L.sc.b' := div_le_self hb'0 L.sc.one_lt_alt.le
    have h7 : Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG * L.sc.b' / D.R.k =
        (Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' := by ring
    rw [h7] at h4
    have h8 : (Formalism.MainNotions.szNst L * L.sc.x ^ L.sc.eps * L.LaG / D.R.k) * L.sc.b' ≤ 1 / 4 * L.sc.b' :=
      mul_le_mul_of_nonneg_right (by linarith) hb'0
    linarith
  · have h3 := (L.win_thin j h1 h2 τ ⟨(D.eTau τ).2, htp, hth⟩).2
    have h4 : L.sc.w'' D.R.n ≤ L.sc.b' := by
      unfold Scale.w''
      refine div_le_self hb'0 ?_
      have hn : (1 : ℝ) ≤ (D.R.n : ℝ) := by
        have : 1 ≤ D.R.n := D.R.ord_pos
        exact_mod_cast this
      nlinarith [L.sc.one_lt_alt]
    linarith
end Formalism.MainNotions.WeightDegreeSizes

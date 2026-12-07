-- Prove2me | solution 1 for GlobalTheory.SpecialSmall.at_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:38:58.514845+00:00
-- url     : https://prove2.me/submissions/755903df-7008-454a-8b3c-dce39d3f608e

import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_e5.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_JointConditionTameBound
import Definitions.hex_80.hex_ca.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CrysOnCond
import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
import Definitions.hex_6a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimesSmallAlongFamily
import Theorems.hex_ed.hex_fd.Thm_GlobalTheory_SpecialSmall_midG_alg
import Theorems.hex_70.hex_8a.Thm_GlobalTheory_SpecialSmall_not_inert_three
import Theorems.hex_ac.hex_6b.Thm_GlobalTheory_SpecialSmall_qd_le_lStar
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_96.hex_34.Thm_Formalism_MainNotions_TwistedPlaces_f_eq
import Theorems.hex_13.hex_cc.Thm_Formalism_MainNotions_TwistedPlaces_f_le_k
import Theorems.hex_c9.hex_c3.Thm_Formalism_MainNotions_TwistedPlaces_lA_ge
import Theorems.hex_2a.hex_09.Thm_Formalism_MainNotions_TwistedPlaces_m_ge_one
import Theorems.hex_b5.hex_48.Thm_Formalism_MainNotions_TwistedPlaces_n_ge_one
import Theorems.hex_2a.hex_51.Thm_Formalism_MainNotions_TwistedPlaces_r_le_two_k
import Theorems.hex_00.hex_64.Thm_Formalism_MainNotions_TwistedPlaces_seven_lt_lStar
import Theorems.hex_7d.hex_b6.Thm_Formalism_MainNotions_TwistedPlaces_t_ge_one
import Theorems.hex_b7.hex_d2.Thm_Formalism_MainNotions_TwistedPlaces_t_le_eta
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ad.hex_16.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockSumMultiplicities_SecondTwistCrystallineSmall_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_a8.hex_8d.Thm_P2M_Formalism_MainNotions_TwistedPlaces_S_le_b__3032aa856e1d
import Theorems.hex_81.hex_95.Thm_P2M_Formalism_MainNotions_TwistedPlaces_eta_le_b__834b4fac9864
import Theorems.hex_11.hex_e0.Thm_P2M_Formalism_MainNotions_TwistedPlaces_rb_lA_le_f6e1c8906f35
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.SpecialSmall
open Filter Real Formalism.MainNotions.TwistedPlaces
namespace GlobalTheory.SpecialSmall
theorem _root_.solution {D : D7} (L : SizeData₂ D) (P : ParameterChoice' D L) (hS : SizesAt L) (C : ℝ) (hC : 1 ≤ C)
    (h3 : 3 ≤ L.sc.x) (h16 : max 16 C ≤ L.sc.x ^ L.sc.eps) (h60 : 60 ≤ L.sc.x ^ (L.sc.ez / 5))
    (hbig : 4 * 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C + L.sc.eps) ≤ Real.exp (L.sc.x ^ L.sc.eps))
    (hbig2 : 32 * L.sc.x ^ (5 + L.sc.eps) ≤ Real.exp (L.sc.x ^ L.sc.eps)) :
    Small L C ∧ 8 ≤ L.sc.L ∧ 60 ≤ D.host.splitBound ∧ C ≤ L.sc.b := by
  have hx0 : 0 < L.sc.x := by linarith
  have hx1 : 1 ≤ L.sc.x := by linarith
  have he := L.sc.eps_pos
  have he' := L.sc.eps_lt
  have hLg : large₂ L = L.sc.x ^ L.sc.eps := rfl
  have hbe : L.sc.b = Real.exp (L.sc.x ^ L.sc.eps) := rfl
  have h16' : 16 ≤ L.sc.x ^ L.sc.eps := (le_max_left _ _).trans h16
  have hCx : C ≤ L.sc.x ^ L.sc.eps := (le_max_right _ _).trans h16

  have hsb : 60 ≤ D.host.splitBound := by
    refine le_trans ?_ L.split_tie
    exact Nat.le_floor (by exact_mod_cast h60)

  have hK := hS.2.2.1.2
  have hT := hS.2.2.2.2.1.2
  unfold Formalism.MainNotions.szTh at hK hT
  have hk5 : (D.R.k : ℝ) ≤ L.sc.x ^ (5 : ℝ) :=
    hK.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))
  have ht1 : (D.R.t : ℝ) ≤ L.sc.x ^ (|L.Ct| + 1) :=
    hT.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by have := le_abs_self L.Ct; linarith))
  have hf := f_le_k D
  have hr := r_le_two_k D
  have hk0 : (0 : ℝ) ≤ D.R.k := by positivity
  have hr0 : (0 : ℝ) ≤ D.R.r := by positivity
  have hf1 : (1 : ℝ) ≤ D.R.f := by rw [f_eq]; linarith [n_ge_one D]
  have hm1 := m_ge_one D
  have ht0 := t_ge_one D
  have hx5 : 0 ≤ L.sc.x ^ (5 : ℝ) := by positivity

  have hfrt : (D.R.f : ℝ) * D.R.r * D.R.t ≤ 2 * L.sc.x ^ (11 + |L.Ct|) := by
    have e : L.sc.x ^ (11 + |L.Ct|) = L.sc.x ^ (5 : ℝ) * L.sc.x ^ (5 : ℝ) * L.sc.x ^ (|L.Ct| + 1) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
    rw [e]
    have h1 : (D.R.f : ℝ) * D.R.r ≤ L.sc.x ^ (5 : ℝ) * (2 * L.sc.x ^ (5 : ℝ)) :=
      mul_le_mul (hf.trans hk5) (hr.trans (by linarith)) hr0 hx5
    calc (D.R.f : ℝ) * D.R.r * D.R.t ≤ (L.sc.x ^ (5 : ℝ) * (2 * L.sc.x ^ (5 : ℝ))) * L.sc.x ^ (|L.Ct| + 1) :=
          mul_le_mul h1 ht1 (by linarith) (by positivity)
      _ = 2 * (L.sc.x ^ (5 : ℝ) * L.sc.x ^ (5 : ℝ) * L.sc.x ^ (|L.Ct| + 1)) := by ring

  have hP : ((D.R.f : ℝ) * D.R.r * D.R.t) ^ C * large₂ L ≤ L.sc.b / 4 := by
    have hfrt0 : (0 : ℝ) ≤ (D.R.f : ℝ) * D.R.r * D.R.t := by positivity
    have h1 : ((D.R.f : ℝ) * D.R.r * D.R.t) ^ C ≤ 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C) := by
      calc ((D.R.f : ℝ) * D.R.r * D.R.t) ^ C ≤ (2 * L.sc.x ^ (11 + |L.Ct|)) ^ C :=
            Real.rpow_le_rpow hfrt0 hfrt (by linarith)
        _ = 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C) := by
            rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx0.le]
    have h2 : 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C) * L.sc.x ^ L.sc.eps =
        2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C + L.sc.eps) := by
      rw [Real.rpow_add hx0]; ring
    have hL0 : 0 ≤ large₂ L := Lg_nonneg L
    calc ((D.R.f : ℝ) * D.R.r * D.R.t) ^ C * large₂ L ≤ 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C) * large₂ L :=
          mul_le_mul_of_nonneg_right h1 hL0
      _ = 2 ^ C * L.sc.x ^ ((11 + |L.Ct|) * C + L.sc.eps) := by rw [hLg, h2]
      _ ≤ L.sc.b / 4 := by rw [hbe]; linarith

  have hlog : 1 ≤ Real.log L.sc.x := by
    have : Real.exp 1 ≤ L.sc.x := by have := Real.exp_one_lt_d9; linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log L.sc.x := Real.log_le_log (Real.exp_pos 1) this
  have hb'0 := b'_pos L
  have hrb' : 16 * (D.R.r * L.sc.b') ≤ D.R.m * L.sc.b := by
    have hA := lA_ge L
    have h16A : 16 ≤ lA L * Real.log L.sc.x := by
      have : 16 ≤ lA L := by rw [hLg] at hA; linarith
      calc (16 : ℝ) = 16 * 1 := by norm_num
        _ ≤ lA L * Real.log L.sc.x := mul_le_mul this hlog (by norm_num) (by linarith)
    have := rb'lA_le L P
    calc 16 * (D.R.r * L.sc.b') ≤ (lA L * Real.log L.sc.x) * (D.R.r * L.sc.b') :=
          mul_le_mul_of_nonneg_right h16A (by positivity)
      _ = D.R.r * L.sc.b' * lA L * Real.log L.sc.x := by ring
      _ ≤ D.R.m * L.sc.b := this

  have hb0 : 0 ≤ L.sc.b := by rw [hbe]; positivity
  have hrL : 16 * (D.R.r * large₂ L) ≤ D.R.m * L.sc.b := by
    have hr5 : (D.R.r : ℝ) ≤ 2 * L.sc.x ^ (5 : ℝ) := by linarith
    have e : L.sc.x ^ (5 + L.sc.eps) = L.sc.x ^ (5 : ℝ) * L.sc.x ^ L.sc.eps := Real.rpow_add hx0 _ _
    have : 16 * (D.R.r * large₂ L) ≤ 32 * L.sc.x ^ (5 + L.sc.eps) := by
      rw [e, hLg]
      have := mul_le_mul_of_nonneg_right hr5 (by positivity : (0 : ℝ) ≤ L.sc.x ^ L.sc.eps)
      linarith
    have : L.sc.b ≤ D.R.m * L.sc.b := le_mul_of_one_le_left hb0 hm1
    have : 32 * L.sc.x ^ (5 + L.sc.eps) ≤ L.sc.b := by rw [hbe]; exact hbig2
    linarith

  have hSb := S_le_b' L P
  have heb := eta_le_b' L P
  have htb := (t_le_eta L P).trans heb
  have hX : (D.R.r : ℝ) * (L.Sc + D.R.t + L.etaSz + large₂ L) ≤ D.R.m * L.sc.b / 4 := by
    have : (D.R.r : ℝ) * (L.Sc + D.R.t + L.etaSz) ≤ D.R.r * (3 * L.sc.b') :=
      mul_le_mul_of_nonneg_left (by linarith) hr0
    have e : (D.R.r : ℝ) * (L.Sc + D.R.t + L.etaSz + large₂ L) = D.R.r * (L.Sc + D.R.t + L.etaSz) + D.R.r * large₂ L := by ring
    rw [e]; linarith

  have hl2r : ∀ l : ℕ, (l = D.host.q ∨ l = D.host.d) → 2 * (D.R.r : ℝ) ≤ l ∧ (0 : ℝ) < l := by
    intro l hl
    have h : 4 * D.R.t * D.R.r + 1 < l := by
      rcases hl with rfl | rfl
      · exact D.host.qd_big.1
      · exact D.host.qd_big.2
    have h' : (4 * D.R.t * D.R.r + 1 : ℝ) < l := by exact_mod_cast h
    have h4 : (0 : ℝ) ≤ 4 * D.R.t * D.R.r := by positivity
    have h5 : (D.R.r : ℝ) ≤ D.R.t * D.R.r := le_mul_of_one_le_left hr0 ht0
    constructor
    · linarith
    · linarith
  have hsmall : Small L C := by
    obtain ⟨hq, hd, hsl⟩ := qd_le_lStar L P
    refine ⟨by linarith [seven_lt_lStar L P], hq, hd, not_inert_three (by omega), ?_, hsl⟩
    intro l hl
    obtain ⟨h2r, hl0⟩ := hl2r l hl
    unfold midG
    exact midG_alg C D.R.f D.R.r D.R.m L.sc.b l L.Sc D.R.t L.etaSz (large₂ L)
      (((D.R.f : ℝ) * D.R.r * D.R.t) ^ C) (by linarith) hf1 hm1 hb0 hr0 h2r hl0 hX hP
  refine ⟨hsmall, ?_, hsb, ?_⟩
  · show 8 ≤ L.sc.x ^ L.sc.eps; linarith
  · rw [hbe]; linarith [Real.add_one_le_exp (L.sc.x ^ L.sc.eps)]
end GlobalTheory.SpecialSmall

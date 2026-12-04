-- Prove2me | solution 1 for GlobalTheory.IndexAssembly.pageLeaves
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:19:52.947275+00:00
-- url     : https://prove2.me/submissions/b19a24ec-0960-4fd2-8ef6-7083f9456d03

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_38.hex_c2.Thm_GlobalTheory_IndexAssembly_mul_DF_le
import Theorems.hex_54.hex_cf.Thm_GlobalTheory_IndexAssembly_three_le_scale_of_pow_bound
import Theorems.hex_67.hex_38.Thm_GlobalTheory_IndexAssembly_one_le_b
import Theorems.hex_5d.hex_e2.Thm_GlobalTheory_IndexAssembly_one_le_PP
import Theorems.hex_06.hex_59.Thm_GlobalTheory_IndexAssembly_sqrt_b_le
import Theorems.hex_e9.hex_6b.Thm_GlobalTheory_IndexAssembly_four_le_n
import Theorems.hex_0c.hex_01.Thm_GlobalTheory_IndexAssembly_cloud_le
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_IndexAssembly_le_Lw
import Theorems.hex_5a.hex_2c.Thm_Formalism_BasicNotions_ParamsT_nW_40
import Theorems.hex_a2.hex_44.Thm_Formalism_BasicNotions_Scale_ez_le
import Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
import Theorems.hex_ee.hex_a6.Thm_Formalism_HC_HostRaw_QS_dvd_condN
import Theorems.hex_d2.hex_b4.Thm_Formalism_HC_HostRaw_d_dvd_condN
import Theorems.hex_56.hex_a9.Thm_Formalism_HC_HostRaw_d_notMem_small
import Theorems.hex_14.hex_26.Thm_Formalism_HC_HostRaw_mem_small_iff
import Theorems.hex_d6.hex_c4.Thm_Formalism_HC_HostRaw_q_dvd_condN
import Theorems.hex_22.hex_f8.Thm_Formalism_HC_HostRaw_q_notMem_small
import Theorems.hex_61.hex_4f.Thm_Formalism_L2_Indef_Tree_OnPage_L_eq_rpow
import Theorems.hex_2a.hex_ee.Thm_Formalism_L2_Indef_Tree_OnPage_one_le_b
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_45.hex_ac.Thm_GlobalTheory_FormalConnection_T_eq
import Theorems.hex_48.hex_37.Thm_GlobalTheory_RunDepth_DF_kaR_le
import Theorems.hex_f3.hex_43.Thm_GlobalTheory_RunDepth_Model_b_eq
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_5e.hex_23.Thm_UpperTheory_cmDatum_smallPrimes_log_bounds_of_params


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {T : Core D} {EX : ErrX D} {Tp : ParamsT D L Pm} {hK : DV.KapDef D} [StarRing (𝓞 D.host.E)]
  {K : Type} [Field K] [NumberField K] [StarRing K] [Algebra (𝓞 T.Q.c.F) (𝓞 K)]
  [Algebra.IsIntegral (𝓞 T.Q.c.F) (𝓞 K)] [Algebra (𝓞 D.host.E) K]
  {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type} [Group P] [Finite P] {c : OnConst}
variable {O : OnObj S P c} {ι : Bs.J → ℕ}
namespace GlobalTheory.IndexAssembly
theorem _root_.solution (h : RunTie T EX Tp hK O ι) (hN : NumTie Tp hK O) (hR : SizeRows Tp hK) : PageLeaves O 1 := by
  obtain ⟨nr, nT2, nNc, nDF, -, -⟩ := hN
  obtain ⟨r1, r2, r3, -, r5, r6, r7, r8, r9, r10, r11, r12⟩ := hR
  have hx := L.sc.one_lt_alt
  have hx0 : 0 < L.sc.x := by linarith
  have eb : O.b = L.sc.b := Model.b_eq h
  have eL : O.L = L.sc.L := by rw [L_eq_rpow, h.x_eq, h.eps_eq]; rfl
  have en : nH O = D.R.n := by unfold nH; rw [h.f_eq]; unfold Ranks.f; push_cast; ring
  have eX : Xp O = L.sc.X' := by unfold Xp; rw [h.x_eq, h.eps_eq]; rfl
  have ea : aa O = L.sc.a := by unfold aa; rw [h.x_eq, eb]; rfl
  have ew : wpp O = L.sc.w'' D.R.n := by unfold wpp; rw [ea, eX, en, h.x_eq]; rfl
  have ed : dl2 O = L.de2 := by unfold dl2; rw [nT2, en, L.typeDensity_eq_card_div]
  have hb := one_le_b L
  have hn : (4 : ℝ) ≤ D.R.n := by exact_mod_cast four_le_n D
  have hPP := one_le_PP Tp
  have hT : (1 : ℝ) ≤ Tp.TO := by exact_mod_cast TO_pos Tp
  have hmk := D.R.m_add_three_le_k
  have hr : (9 : ℝ) ≤ D.R.r := by exact_mod_cast (show 9 ≤ D.R.r by unfold Ranks.r; omega)
  have hf : (1 : ℝ) ≤ D.R.f := by have := four_le_n D; exact_mod_cast (show 1 ≤ D.R.f by unfold Ranks.f; omega)
  have hL : 10 ≤ L.sc.L := le_trans (by linarith) (Real.rpow_le_rpow_of_exponent_le hx.le
    (show L.sc.ez / 5 ≤ L.sc.eps by linarith [L.sc.ez_pos, L.sc.ez_le]))
  have hX1 : 1 ≤ L.sc.X' := Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hc := cloud_le Pm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ExponentSmallBound; rw [h.eps_eq]; exact ⟨L.sc.eps_pos, L.sc.eps_lt⟩
  · unfold HalfDegreeAtLeastFour; rw [en]; exact hn
  · unfold PrimeCongruenceConditions; rw [h.cmQuadraticForm_eq_alternatingForm, h.dd_eq]; exact ⟨D.host.hyp.1, D.host.hyp.2.1, D.host.hyp.2.2.1, D.host.hyp.2.2.2.1⟩
  · unfold DegreeAtLeastFortyFour; rw [en, h.m_eq]; exact ⟨by exact_mod_cast r11, r12⟩
  · unfold DimensionExceedsDegreeByThree; rw [h.m_eq, h.k_eq]; exact_mod_cast hmk
  · unfold RankAndLengthLowerBounds; rw [nr, eL]; exact ⟨hr, hL⟩
  · unfold LeafSZ1; rw [h.T_eq, eb]
    exact ⟨by linarith, (le_mul_of_one_le_right (by linarith) hPP).trans (Tp.TO_PP'.trans (sqrt_b_le L))⟩
  · refine ⟨D.R.f, h.f_eq.symm, fun j => ⟨fun _ => 2 * L.sc.b, ?_, fun _ => ⟨by linarith, by rw [eb]⟩⟩⟩
    rw [h.wt_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  · unfold SupportGapBounds; rw [ew, eX, eb, h.k_eq, h.Sc_eq, h.eta_eq]; exact ⟨Pm.kS_le, hc⟩
  · unfold EtaPowerBound; rw [ew, eb, h.eta_eq]; exact r1
  · unfold LeafSign; rw [h.Sc_eq, h.eta_eq]; exact ⟨L.Sc_pos.le, L.etaSz_pos.le⟩
  · refine ⟨D.R.t, Nat.cast_nonneg _, ?_⟩
    rw [eX, h.k_eq, h.m_eq]
    unfold Ranks.N at r10
    push_cast at r10
    exact r10
  · unfold LogPrimeProductBound; rw [h.cmQuadraticForm_eq_alternatingForm, h.dd_eq, h.m_eq]; exact r8
  · unfold ProductWithRatioBound; rw [h.k_eq, h.bp_eq, eb]; exact r9
  · unfold ConductorCongruentPrimePair; rw [h.jets_eq_fact, h.g2_eq, h.cmQuadraticForm_eq_alternatingForm, h.dd_eq, h.sm_eq, eb]
    exact ⟨D.host.g_prime 0, D.host.g_prime 1, r7 0, r7 1, D.host.g_ne, D.host.condN,
      ⟨D.host.q_dvd_condN, D.host.d_dvd_condN, fun p hp => ⟨(D.host.mem_small_iff.1 hp).1.one_lt,
        (D.host.mem_small_iff.1 hp).2.trans D.host.QS_dvd_condN⟩⟩, Pm.g_mod 0, Pm.g_mod 1⟩
  · exact ⟨Tp.PP, hPP, by rw [h.T_eq, eb]; exact Tp.precision_cube_order_sq_le_sqrt.trans (sqrt_b_le L)⟩
  · unfold PowerTwelveBound; rw [h.f_eq, nr, eL, eb]
    have hZ : 1 ≤ zBase L := by
      unfold zBase
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hf (by linarith)) (by linarith)
    have h1 : zBase L ^ 12 ≤ zBase L ^ Tp.eP := by
      have := Real.rpow_le_rpow_of_exponent_le hZ Tp.eP_ge
      rwa [show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have h2 : zBase L ^ Tp.eP ≤ Tp.PP := by
      rw [Tp.PP_eq]; exact le_mul_of_one_le_left (by positivity) Tp.one_le_CP
    exact h1.trans (h2.trans ((le_mul_of_one_le_left (by linarith) hT).trans (Tp.TO_PP'.trans (sqrt_b_le L))))
  · unfold DiscriminantDegreeBound; rw [nDF]; exact ⟨Nat.cast_nonneg _, Tp.nWn, by exact_mod_cast Tp.nW_40, r3⟩
  · have hm : (0 : ℝ) < D.R.m := by exact_mod_cast (show 0 < D.R.m by omega)
    have hD : 1 ≤ Tp.Dp := by
      rw [Tp.Dp_eq]
      exact Nat.mul_pos (by exact_mod_cast hf) (Nat.choose_pos (by unfold Ranks.r; omega))
    refine ⟨Tp.PP, Tp.Dp, hPP, by exact_mod_cast hD, ?_⟩
    rw [ed, h.k_eq, h.f_eq, h.x_eq, h.T_eq, h.m_eq, mul_assoc (Tp.TO : ℝ)]
    have h1 := (div_le_iff₀ (mul_pos hm L.thickDensity_pos)).1 Tp.TO_ge
    have h2 : L.sc.x ≤ L.sc.x ^ Tp.Cp := by
      have := Real.rpow_le_rpow_of_exponent_le hx.le Tp.Cp_ge
      rwa [Real.rpow_one] at this
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans h1
  · unfold TwistDensityBounds; rw [ed, h.x_eq, h.eps_eq]; exact ⟨r5, D.host.Lw, by exact_mod_cast le_Lw L, r6⟩
  · unfold TimeDiscriminantBound; rw [nDF, h.T_eq, h.k_eq, h.f_eq, eb]
    obtain ⟨j, hj, e⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 D.R.m) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
      fun j => WeightAlgebra.DF (lR Tp hK j)
    have hj' : InR D j := Finset.mem_Icc.1 hj
    have h1 : (Tp.TO : ℝ) * topDeg Tp hK ≤ WeightAlgebra.DF (kaR Tp hK j) := by
      unfold topDeg; rw [e]; exact_mod_cast mul_DF_le Tp hK hj'
    have h2 := (DF_kaR_le D L Pm Tp hK (three_le_scale_of_pow_bound r2) r9 j hj').1
    have h3 : L.Sc + L.etaSz ≤ L.sc.b :=
      (le_mul_of_one_le_left (add_pos L.Sc_pos L.etaSz_pos).le hX1).trans hc
    refine h1.trans (h2.trans ?_)
    calc _ ≤ (D.R.k : ℝ) * (2 * (D.R.f : ℝ) * L.sc.b + (D.R.f : ℝ) * L.sc.b) := by gcongr
      _ = _ := by ring
  · unfold TieVd; rw [h.vd_eq, h.sm_eq, h.cmQuadraticForm_eq_alternatingForm, h.dd_eq, eL]
    exact ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast D.host.QS_pos), (UpperTheory.cmDatum_smallPrimes_log_bounds_of_params D L Pm).1,
      D.host.q_notMem_small, D.host.d_notMem_small⟩
  · unfold SecondRatioDefinition; rw [ea, ew, h.depthNumbers_threshold_eq]; rfl
  · unfold TieBp; rw [ea, eX, h.bp_eq]; rfl
  · unfold TieNc; rw [nNc, ed, en, eb, h.k_eq, h.x_eq, h.eps_eq, L.typeDensity_eq_card_div, two_mul, Real.rpow_add hx0]
    unfold budgetNc rankBudget
    rw [Real.rpow_neg hx0.le]
    have := Real.rpow_pos_of_pos hx0 L.sc.eps
    change _ * _ * L.sc.b * _ / _ = _
    field_simp
end GlobalTheory.IndexAssembly

-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.row_bound_of_rows_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:33:53.814951+00:00
-- url     : https://prove2.me/submissions/0a7a331d-64b6-43c5-b0c4-047784cb8591

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_1b.hex_6a.Thm_Formalism_MainNotions_BridgeLemma_gaG_sum_le
import Theorems.hex_eb.hex_1a.Thm_Formalism_MainNotions_BridgeLemma_rowBound_loop
import Theorems.hex_18.hex_5d.Thm_Formalism_MainNotions_BridgeLemma_d_one_le_L
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_0c.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_d_m_eq
import Theorems.hex_ea.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_d_Dstar_pos
import Theorems.hex_c3.hex_eb.Thm_Formalism_MainNotions_BridgeLemma_d_GamP_eq
import Theorems.hex_76.hex_ee.Thm_Formalism_MainNotions_BridgeLemma_parameters_of_hypotheses
import Theorems.hex_42.hex_44.Thm_Formalism_HermitianLatticeCounting_P_invSqrtPowLeExp
import Theorems.hex_53.hex_0e.Thm_Formalism_HermitianLatticeCounting_P_singleRowBound
import Theorems.hex_d7.hex_8b.Thm_Formalism_HermitianLatticeCounting_P_sumDegenerateRowsLe
import Theorems.hex_72.hex_dc.Thm_Formalism_HermitianLatticeCounting_P_sumNondegenerateRowsLe
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_25.hex_da.Thm_P2M_Formalism_HermitianLatticeCounting_P_expSumLe__df314b095d55


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (C : ℝ) (hC : 1 ≤ C) : ∃ K₀ : ℝ, ∀ {D : D7} {large₂ : SizeData₂ D} (X : TermTie D) {u u' : D.what₂.Word}
    {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1) {C' Cl Cg cb Cu cT CT C0 A : ℝ},
    Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A → 4 ≤ D.R.m → 1 ≤ Cl → CT ≤ C → large₂.CGam ≤ C →
    K₀ * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k →
    6 * Real.log (3 * C0) ≤ (D.R.k : ℝ) * D.R.f * Real.log D.R.k →
    UnitaryVolumeMass.FormAt D u → LatticeSumBounds.XiHyp C D.R.k D.R.m D.R.f large₂.sc.b D.host.v (NT D u) (XiB D large₂ u C) →
    RowsND X Y C → RowsDeg X Y C → RowsOne X Y C → ∀ c : ℝ, c ≤ 1 / 3 → UnitaryVolumeMass.LoopPairSumBound D u u' c := by
  obtain ⟨K1, H1⟩ := Formalism.HermitianLatticeCounting.P.sumNondegenerateRowsLe C hC
  obtain ⟨K2, H2⟩ := Formalism.HermitianLatticeCounting.P.sumDegenerateRowsLe C hC
  obtain ⟨K3, H3⟩ := Formalism.HermitianLatticeCounting.P.singleRowBound C hC
  refine ⟨max K1 (max K2 K3), ?_⟩
  intro D large₂ X u u' C1 Y C' Cl Cg cb Cu cT CT C0 A hH hm hCl hCT hG hK hx hF hXi hn hd h1 c hc S hS
  have hL := d_one_le_L D large₂
  have hmfL : 0 ≤ (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L := by positivity
  have hKi : ∀ K : ℝ, K ≤ max K1 (max K2 K3) → K * (D.R.m : ℝ) ^ 5 * D.R.f * large₂.sc.L ≤ D.R.k := by
    intro K hKle
    refine le_trans ?_ hK
    have := mul_le_mul_of_nonneg_right hKle hmfL
    nlinarith
  have P1 := parameters_of_hypotheses D large₂ hH.1 u hm hCl hCT hG (hKi K1 (le_max_left _ _))
  have P2 := parameters_of_hypotheses D large₂ hH.1 u hm hCl hCT hG (hKi K2 (le_trans (le_max_left _ _) (le_max_right _ _)))
  have P3 := parameters_of_hypotheses D large₂ hH.1 u hm hCl hCT hG (hKi K3 (le_trans (le_max_right _ _) (le_max_right _ _)))
  have E1 := H1 _ _ _ _ _ _ _ _ _ P1 hXi
  have E2 := H2 _ _ _ _ _ _ _ _ _ P2 hXi
  have e := d_m_eq D
  rw [e] at P3
  have E3 := H3 _ _ _ _ _ _ _ _ P3
  have hk1 : 1 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have hb := d_two_le_b D large₂
  have E1' := Formalism.HermitianLatticeCounting.P.invSqrtPowLeExp D.R.k D.R.f large₂.sc.b (gg D) hk1 (by linarith) P1.2.2.2.2.1

  obtain ⟨_, _, _, _, _, _, _, _, _, h10, _⟩ := hH.1.2.1
  have hC0 : 1 ≤ C0 := hH.1.2.2
  have hD := d_Dstar_pos D
  have hw : (GamS D large₂ ^ 2)⁻¹ ≤ C0 * rDD D u' := by
    have h := (h10 u').1
    rw [d_GamP_eq D large₂ u'] at h
    have e2 : GamS D large₂ ^ (-2 : ℤ) = (GamS D large₂ ^ 2)⁻¹ := by
      rw [zpow_neg]; norm_cast
    rw [e2, div_le_iff₀ (by linarith)] at h
    unfold rDD
    rw [mul_div_assoc', le_div_iff₀ hD]
    linarith
  have hr : 0 ≤ rDD D u' := by unfold rDD; positivity
  have tot := gaG_sum_le X Y hF (rowBound_loop X Y hn hd h1) S hS
  rw [← Finset.sum_mul] at tot
  set x : ℝ := (D.R.k : ℝ) * D.R.f * Real.log D.R.k with hxdef
  have hx0 : 0 ≤ x := by
    have : 0 ≤ Real.log (D.R.k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    positivity
  have T := Formalism.HermitianLatticeCounting.P.expSumLe' C0 x hC0 hx
  have B : (∑ s ∈ Finset.Icc 2 D.R.k,
        LatticeSumBounds.ndRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C)) * rDD D u' +
      (∑ s ∈ Finset.Icc 2 D.R.k,
        LatticeSumBounds.degRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C)) +
      oneB D large₂ C * rDD D u' ≤ Real.exp (-x / 3) * rDD D u' := by
    have a1 := mul_le_mul_of_nonneg_right (E1.trans E1') hr
    have a2 : (∑ s ∈ Finset.Icc 2 D.R.k,
        LatticeSumBounds.degRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C)) ≤
        Real.exp (-x / 2) * (C0 * rDD D u') :=
      E2.trans (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le)
    have a3 : oneB D large₂ C * rDD D u' ≤ Real.exp (-x) * rDD D u' := mul_le_mul_of_nonneg_right E3 hr
    have T' := mul_le_mul_of_nonneg_right T hr
    have p1 : 0 ≤ Real.exp (-4 * x) * rDD D u' := mul_nonneg (Real.exp_pos _).le hr
    have p3 : 0 ≤ Real.exp (-x) * rDD D u' := mul_nonneg (Real.exp_pos _).le hr
    nlinarith
  have hdu : (0 : ℝ) ≤ (D.duS u : ℝ) := Nat.cast_nonneg _
  calc gaG D * ∑ p ∈ S, ‖D.s.pval p‖ ≤ (D.duS u : ℝ) * (Real.exp (-x / 3) * rDD D u') :=
        tot.trans (mul_le_mul_of_nonneg_left B hdu)
    _ ≤ (D.duS u : ℝ) * (Real.exp (-(c * (D.R.k : ℝ) * (D.R.f : ℝ) * Real.log (D.R.k : ℝ))) * rDD D u') := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hr) hdu
        have : c * x ≤ 1 / 3 * x := mul_le_mul_of_nonneg_right hc hx0
        rw [hxdef] at this ⊢
        nlinarith
    _ = _ := by unfold rDD; ring
end Formalism.MainNotions.BridgeLemma

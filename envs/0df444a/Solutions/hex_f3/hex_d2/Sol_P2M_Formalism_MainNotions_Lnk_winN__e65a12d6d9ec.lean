-- Prove2me | solution 1 for P2M_Formalism_MainNotions_Lnk_winN__e65a12d6d9ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:15:58.868623+00:00
-- url     : https://prove2.me/submissions/cb5bdccf-84c3-4017-a063-e51809440060

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_52.hex_ea.Thm_Formalism_MainNotions_Lnk_one_le_n
import Theorems.hex_ca.hex_cd.Thm_P2M_Formalism_MainNotions_Lnk_rpow_mono__bf202abde2c4
import Theorems.hex_0f.hex_06.Thm_Formalism_HC_Frame_cyclic_order_le_exponent
import Theorems.hex_fa.hex_06.Thm_Formalism_HC_Frame_exponent_eq_index_mul_cyclic_order
import Theorems.hex_49.hex_0b.Thm_Formalism_HC_Frame_n0_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.Lnk
theorem _root_.solution (hT : D.host.secondSet_card_lower_bound) (sN : SizeN L) (sLw : SizeLw L) (CT ka : ℝ) (hCT : D.host.CT2 ≤ CT)
    (hCT0 : 0 < CT) (hk1 : ka ≤ L.sc.eps / 2) (hk2 : 12 * ka * CT ^ 2 ≤ L.sc.eps ^ 2)
    (h3 : 3 ≤ L.sc.x) (hE : 2 * Real.log (Real.log L.sc.x) ≤ ka * Real.log L.sc.x) :
    L.sc.x ^ (-L.sc.eps) ≤ (D.host.T2.card : ℝ) / D.R.n := by
  have hx : 0 < L.sc.x := by linarith
  have he : 0 < L.sc.eps := L.sc.eps_pos
  have hy1 : 1 ≤ Real.log L.sc.x := by
    have h1 : Real.exp 1 ≤ L.sc.x := by have := Real.exp_one_lt_d9; linarith
    have h := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h
  have hy0 : 0 < Real.log L.sc.x := by linarith
  have hn1 : (1 : ℝ) ≤ D.R.n := one_le_n D.R
  have hn0 : (0 : ℝ) < D.R.n := by linarith
  have hLw2 : (2 : ℝ) ≤ D.host.Lw := by exact_mod_cast D.host.two_le_Lw
  have hLw0 : (0 : ℝ) < D.host.Lw := by linarith
  have hm1 : (1 : ℝ) ≤ (D.R.n0 : ℝ) := by exact_mod_cast D.R.toFrame.n0_pos
  have hm0 : (0 : ℝ) < (D.R.n0 : ℝ) := by linarith
  have hmn : (D.R.n0 : ℝ) ≤ (D.R.n : ℝ) := by exact_mod_cast D.R.toFrame.cyclic_order_le_exponent
  have hlogn0 : 0 ≤ Real.log (D.R.n0 : ℝ) := Real.log_nonneg hm1
  have hlogn : Real.log (D.R.n0 : ℝ) ≤ 9 / 4 * Real.log L.sc.x := by
    have h := Real.log_le_log hm0 (hmn.trans (sN.2.trans
      (rpow_mono' L.sc (b := 9 / 4) (by unfold szTh; linarith [L.sc.eps_lt]))))
    rwa [Real.log_rpow hx] at h
  have hlw0 : 0 ≤ Real.log (D.host.Lw : ℝ) := Real.log_nonneg (by linarith)
  have hlw : Real.log (D.host.Lw : ℝ) ≤ ka * Real.log L.sc.x := by
    have h := Real.log_le_log hLw0 sLw
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hnE : (D.R.n : ℝ) = (D.R.o : ℝ) * (D.R.n0 : ℝ) := by exact_mod_cast D.R.toFrame.exponent_eq_index_mul_cyclic_order
  unfold Host.secondSet_card_lower_bound at hT
  set S : ℝ := Real.sqrt (Real.log (D.R.n0 : ℝ) * Real.log (D.host.Lw : ℝ)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSle : S ≤ 9 / 20 * (L.sc.eps * Real.log L.sc.x) / CT := by
    rw [hS]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have h1 : Real.log (D.R.n0 : ℝ) * Real.log (D.host.Lw : ℝ) ≤
        (9 / 4 * Real.log L.sc.x) * (ka * Real.log L.sc.x) :=
      mul_le_mul hlogn hlw hlw0 (by positivity)
    have h2 : (9 / 20 * (L.sc.eps * Real.log L.sc.x) / CT) ^ 2 =
        81 / 400 * (L.sc.eps ^ 2 * Real.log L.sc.x ^ 2) / CT ^ 2 := by
      rw [div_pow, mul_pow, mul_pow]; norm_num
    rw [h2, le_div_iff₀ (by positivity)]
    have h3' : (9 / 4 * Real.log L.sc.x) * (ka * Real.log L.sc.x) * CT ^ 2 =
        3 / 16 * ((12 * ka * CT ^ 2) * Real.log L.sc.x ^ 2) := by ring
    have h4 : (12 * ka * CT ^ 2) * Real.log L.sc.x ^ 2 ≤ L.sc.eps ^ 2 * Real.log L.sc.x ^ 2 :=
      mul_le_mul_of_nonneg_right hk2 (by positivity)
    have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ CT ^ 2)
    have h6 : 0 ≤ L.sc.eps ^ 2 * Real.log L.sc.x ^ 2 := by positivity
    linarith
  have hCS : D.host.CT2 * S ≤ 9 / 20 * (L.sc.eps * Real.log L.sc.x) := by
    have h1 : D.host.CT2 * S ≤ CT * S := mul_le_mul_of_nonneg_right hCT hS0
    have h2 : CT * S ≤ CT * (9 / 20 * (L.sc.eps * Real.log L.sc.x) / CT) := mul_le_mul_of_nonneg_left hSle hCT0.le
    have h3' : CT * (9 / 20 * (L.sc.eps * Real.log L.sc.x) / CT) = 9 / 20 * (L.sc.eps * Real.log L.sc.x) := by
      field_simp
    linarith
  have hk1' : ka * Real.log L.sc.x ≤ L.sc.eps / 2 * Real.log L.sc.x := mul_le_mul_of_nonneg_right hk1 hy0.le
  have hey : 0 < L.sc.eps * Real.log L.sc.x := mul_pos he hy0
  have hexp : L.sc.x ^ (-L.sc.eps) * L.sc.x ^ (L.sc.eps / 100) ≤ Real.exp (-(D.host.CT2 * S)) / D.host.Lw := by
    rw [← Real.rpow_add hx, Real.rpow_def_of_pos hx, le_div_iff₀ hLw0]
    calc Real.exp (Real.log L.sc.x * (-L.sc.eps + L.sc.eps / 100)) * (D.host.Lw : ℝ)
        = Real.exp (Real.log L.sc.x * (-L.sc.eps + L.sc.eps / 100)) * Real.exp (Real.log (D.host.Lw : ℝ)) := by
          rw [Real.exp_log hLw0]
      _ = Real.exp (Real.log L.sc.x * (-L.sc.eps + L.sc.eps / 100) + Real.log (D.host.Lw : ℝ)) :=
          (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(D.host.CT2 * S)) := Real.exp_le_exp.mpr (by linarith)
  have hxe : 0 ≤ L.sc.x ^ (-L.sc.eps) := Real.rpow_nonneg hx.le _
  rw [le_div_iff₀ hn0]
  calc L.sc.x ^ (-L.sc.eps) * (D.R.n : ℝ) = L.sc.x ^ (-L.sc.eps) * (D.R.o : ℝ) * (D.R.n0 : ℝ) := by rw [hnE]; ring
    _ ≤ L.sc.x ^ (-L.sc.eps) * L.sc.x ^ (L.sc.eps / 100) * (D.R.n0 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left L.o_tie hxe) hm0.le
    _ ≤ Real.exp (-(D.host.CT2 * S)) / D.host.Lw * (D.R.n0 : ℝ) := mul_le_mul_of_nonneg_right hexp hm0.le
    _ = (D.R.n0 : ℝ) * Real.exp (-(D.host.CT2 * S)) / D.host.Lw := by ring
    _ ≤ _ := hT
end Formalism.MainNotions.Lnk

-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.bFromCap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:30.708262+00:00
-- url     : https://prove2.me/submissions/edace9da-4c65-4fd6-84ab-e4a1a2b538d6

import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr
import Theorems.hex_76.hex_22.Thm_Formalism_FourierDecayAlt_TL_PT_mulL
import Theorems.hex_08.hex_12.Thm_Formalism_FourierDecayAlt_TL_PT_mulR
import Theorems.hex_05.hex_3f.Thm_Formalism_FourierDecayAlt_TL_PT_lag
import Theorems.hex_bd.hex_3f.Thm_Formalism_FourierDecayAlt_TL_ptP
import Theorems.hex_7b.hex_bb.Thm_Formalism_FourierDecayAlt_TL_ptM
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_59.hex_90.Thm_Formalism_FourierDecayAlt_TL_capConj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Finset Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution : BFromCap := by
  intro A _ _ _ _ r L st hA Y hY hinv hinv'
  have hc := fun s => capConj A r L st hA Y hY hinv hinv' s
  obtain ⟨hAv, hBv⟩ := ptM L Y
  obtain ⟨hAr, hBr⟩ := ptP L Y
  have P1 : PT (r + 1) (fun s : ℂ => L.Avr (Y - s) * (nP L st Y 0 + s • bP L st Y) + L.Bvr (Y - s) * nP L st Y 1)
      (algebraMap ℂ A ((-1) ^ r) * bP L st Y) := by
    have t1 := (hAv.mulR (nP L st Y 0)).up
    have t2 := (hAv.mulR (bP L st Y)).mulS
    have t3 := (hBv.mulR (nP L st Y 1)).up
    exact ((t1.add t2).add t3).congr (fun s => by rw [mul_add, mul_smul_comm]) (by simp)
  have P2 : PT (r + 1) (fun s : ℂ => (L.Avr Y * st.QQ Y 0 0 + L.Bvr Y * st.QQ Y 1 0 - s • bM L st Y) * L.Ar (Y + s) +
      (L.Avr Y * st.QQ Y 0 1 + L.Bvr Y * st.QQ Y 1 1) * L.Br (Y + s)) (-bM L st Y) := by
    have t1 := (hAr.mulL (L.Avr Y * st.QQ Y 0 0 + L.Bvr Y * st.QQ Y 1 0)).up
    have t2 := (hAr.mulL (-bM L st Y)).mulS
    have t3 := (hBr.mulL (L.Avr Y * st.QQ Y 0 1 + L.Bvr Y * st.QQ Y 1 1)).up
    exact ((t1.add t2).add t3).congr
      (fun s => by rw [sub_mul, smul_mul_assoc, neg_mul, smul_neg, sub_eq_add_neg]) (by simp)
  have hl1 := P1.lag
  have hl2 := P2.lag
  constructor
  · have h1 : algebraMap ℂ A ((-1) ^ r) * bP L st Y =
        ∑ s : Fin (r + 2), ((F7.lagCo (fun j : Fin (r + 2) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ) •
          (L.Dbi ^ (s : ℕ) * cst L st Y * L.Db ^ (s : ℕ)) := by
      rw [hl1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(hc s).1]
    rw [← h1, Algebra.smul_def, ← mul_assoc, ← map_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one,
      one_mul]
  · have h2 : -bM L st Y =
        ∑ s : Fin (r + 2), ((F7.lagCo (fun j : Fin (r + 2) => ((j : ℕ) : ℝ)) s : ℝ) : ℂ) •
          (L.Di ^ (s : ℕ) * cst L st Y * L.D ^ (s : ℕ)) := by
      rw [hl2]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [(hc s).2]
    rw [← h2, neg_neg]
end Formalism.FourierDecayAlt.TL

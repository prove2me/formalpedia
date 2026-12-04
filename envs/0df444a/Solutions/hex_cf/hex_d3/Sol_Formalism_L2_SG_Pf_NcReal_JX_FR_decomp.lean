-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcReal.JX.FR.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:03:51.016358+00:00
-- url     : https://prove2.me/submissions/e805d6c3-2ab4-405a-9ddb-72e6ce854834

import Mathlib
import Definitions.hex_d0.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FrameRow
import Definitions.hex_00.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXPS
import Definitions.hex_27.hex_13.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_PjFrameRow
import Theorems.hex_15.hex_e8.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_decomp0
import Theorems.hex_ff.hex_b4.Thm_Formalism_L2_SG_Pf_NcReal_JX_FR_fr_smul_l
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_45.hex_0b.Thm_Formalism_L2_SG_Pf_NcReal_JX_isFrameJ_of
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_cb.hex_55.Thm_Formalism_MainNotions_LevelRaisingOperators_CommF_congr
import Theorems.hex_33.hex_83.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_congr
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_76.hex_02.Thm_P2M_Formalism_MainNotions_BridgeLemma__frSR_congr_0d15b37ffd01


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory NumberField Formalism.BasicNotions
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.FR
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf.NcReal.JX.FR
theorem _root_.solution {n r k : ℕ} (hn : n = 2 * r + k + 1) {ε : Fin n → Bool} {e f : Fin r → Fin n → ℂ}
    {wf : Fin k → Fin n → ℂ} {z : Fin n → ℂ} {T : ℝ} (hT : 0 < T)
    (hee : ∀ a b, hJ ε (e a) (e b) = 0) (hff : ∀ a b, hJ ε (f a) (f b) = 0)
    (hef : ∀ a b, hJ ε (e a) (f b) = if a = b then 1 else 0)
    (hww : ∀ a b, hJ ε (wf a) (wf b) = if a = b then 1 else 0)
    (hew : ∀ c a, hJ ε (e c) (wf a) = 0) (hfw : ∀ c a, hJ ε (f c) (wf a) = 0)
    (hez : ∀ a, hJ ε (e a) z = 0) (hfz : ∀ a, hJ ε (f a) z = 0) (hzz : hJ ε z z = -(T : ℂ))
    (hzw : ∀ a, hJ ε z (wf a) = 0) (y : Fin n → ℂ) (hye : ∀ a, hJ ε (e a) y = 0) (hyf : ∀ a, hJ ε (f a) y = 0) :
    y = ∑ c, hJ ε (wf c) y • wf c + (-(hJ ε z y) / (T : ℂ)) • z := by
  subst hn
  have hF := isFrameJ_of hT hee hff hef hww hew hfw hez hfz hzz hzw
  have h := decomp0 hF y hye hyf
  conv_lhs => rw [h]
  rw [sub_eq_add_neg]
  congr 1
  unfold z0v
  rw [fr_smul_l, smul_smul, ← neg_smul]
  congr 1
  have hs : ((((Real.sqrt T)⁻¹ : ℝ)) : ℂ) * ((((Real.sqrt T)⁻¹ : ℝ)) : ℂ) = ((T : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hT.le, Complex.ofReal_inv]
  rw [Complex.star_def, Complex.conj_ofReal]
  calc -((((Real.sqrt T)⁻¹ : ℝ) : ℂ) * hJ ε z y * (((Real.sqrt T)⁻¹ : ℝ) : ℂ))
      = -(hJ ε z y * ((((Real.sqrt T)⁻¹ : ℝ) : ℂ) * (((Real.sqrt T)⁻¹ : ℝ) : ℂ))) := by ring
    _ = -hJ ε z y / (T : ℂ) := by rw [hs]; ring
end Formalism.L2.SG.Pf.NcReal.JX.FR

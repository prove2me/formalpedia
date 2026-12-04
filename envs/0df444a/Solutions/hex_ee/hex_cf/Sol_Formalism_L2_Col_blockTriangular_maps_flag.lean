-- Prove2me | solution 1 for Formalism.L2.Col.blockTriangular_maps_flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:21.171779+00:00
-- url     : https://prove2.me/submissions/ff579a4a-0bf3-4f83-b921-dcf94a2b48b6

import Definitions.hex_89.hex_bf.Def_Formalism_LocalToGlobal_Columns_ChainOneB
import Definitions.hex_af.hex_b8.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_ChainCounts
import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Theorems.hex_b0.hex_9c.Thm_Formalism_L2_Col_linearEquiv_apply_eq_sum_columns
import Theorems.hex_d9.hex_96.Thm_Formalism_L2_Col_scaledCoord_integral_of_stabilizer
import Theorems.hex_53.hex_53.Thm_Formalism_L2_Col_ob2Beta_lt
import Theorems.hex_f0.hex_0a.Thm_Formalism_L2_Col_zpow_inv_mul_rearrange
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_e4.hex_04.Thm_Formalism_L2_Col_ciIntAt_div
import Theorems.hex_25.hex_a6.Thm_Formalism_L2_Col_ciIntAt_q
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_69.hex_29.Thm_Formalism_L2_Col_ciMem_sclLat
import Theorems.hex_d9.hex_6a.Thm_Formalism_L2_Col_ciQ_ne_zero
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq : ((q : ℕ) : 𝓞 E) ∈ P.asIdeal) (hu : ((q : ℕ) : 𝓞 E) ∉ P.asIdeal ^ 2) {k₀ rS r t n c s : ℕ}
    (hr : k₀ + rS < r) (hs : s < r ∨ ∃ i, s = r + i * t) {κ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)}
    (hκ : κ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1))
    (hB : (ob2M P q κ).BlockTriangular fun l => betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1))
    {x : Sp E (n + c)} (hx : x ∈ LocE.flagS P q k₀ rS n c s) : κ x ∈ LocE.flagS P q k₀ rS n c s := by
  have hq0 := ciQ_ne_zero hu
  unfold LocE.flagS at hx ⊢
  rw [ciMem_sclLat] at hx ⊢
  intro l
  rw [linearEquiv_apply_eq_sum_columns κ x l, Finset.mul_sum]
  refine ciIntAt_sum _ _ fun l' _ => ?_
  have hx' := hx l'
  have hA := scaledCoord_integral_of_stabilizer (P := P) hq0 hκ l l'
  have hred : betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l'.1) < betaExponentOfRanks k₀ rS r t (LocE.fPos k₀ c n l.1) →
      redP P (κ (Pi.single l' 1) l * (q : E) ^ (LocE.scE n (fun i => i + 1) l'.1 - LocE.scE n (fun i => i + 1) l.1)) = 0 :=
    fun h => hB h
  rw [zpow_inv_mul_rearrange (q : E) hq0 _ (LocE.scE n (fun i => i + 1) l'.1) _
    (if LocE.bd5 k₀ rS s ≤ symIdx k₀ rS (LocE.fPos k₀ c n l'.1) then 1 else 0)]
  refine IntAt.mul ?_ hx'
  by_cases h1 : LocE.bd5 k₀ rS s ≤ symIdx k₀ rS (LocE.fPos k₀ c n l'.1) <;>
    by_cases h2 : LocE.bd5 k₀ rS s ≤ symIdx k₀ rS (LocE.fPos k₀ c n l.1)
  · rw [if_pos h1, if_pos h2, sub_self, zpow_zero, mul_one]
    exact hA
  · rw [if_pos h1, if_neg h2, sub_zero, zpow_one]
    exact hA.mul ciIntAt_q
  · rw [if_neg h1, if_pos h2, zero_sub, zpow_neg_one, ← div_eq_mul_inv]
    exact ciIntAt_div hq hu hA (hred (ob2Beta_lt hr hs (not_le.1 h1) h2))
  · rw [if_neg h1, if_neg h2, sub_self, zpow_zero, mul_one]
    exact hA
end Formalism.L2.Col

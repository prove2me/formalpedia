-- Prove2me | solution 1 for Formalism.L2.Ker.modulus_div_prime_pow_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T18:41:23.418556+00:00
-- url     : https://prove2.me/submissions/fd47033a-0b11-4007-a215-55717ecfe9c5

import Mathlib
import Definitions.hex_c1.hex_9a.Def_Formalism_LocalToGlobal_KernelLattices_MatrixKernelDiamondCommutation
import Definitions.hex_d8.hex_3b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DoubleCosetDecompositionAll
import Definitions.hex_5c.hex_f4.Def_Formalism_LocalToGlobal_Columns_GSetLemmas
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_50.hex_f4.Def_Formalism_LocalToGlobal_Columns_ChainInstY
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_a3.hex_ce.Def_Formalism_LocalToGlobal_Columns_TiedUpDnA
import Definitions.hex_28.hex_2d.Def_Formalism_LocalToGlobal_Columns_DecoOwed
import Definitions.hex_66.hex_f7.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PenultimateKernelDiamondInvariant
import Theorems.hex_9d.hex_99.Thm_Formalism_L2_Ker_qB_dvd
import Theorems.hex_e6.hex_7e.Thm_Formalism_L2_Ker_intAt_qpow3
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_18.hex_7e.Thm_Formalism_L2_Ker_intAt_natCast_kernel_local_factors
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_Ker_qOf_pos
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
variable {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu)) {u : Pr.Word}
namespace Formalism.L2.Ker
theorem _root_.solution (w : rowSG Pr sel mu) (b : ℕ) (hb : b ≤ cst.B) :
    IntAt w.1 (((qOf w.1 : X.E) ^ b)⁻¹ * ((cBof sel mu cst u : ℕ) : X.E)) := by
  obtain ⟨kB, hkB⟩ := qB_dvd sel mu cst u w
  obtain ⟨j, hj⟩ : ∃ j, cst.B = b + j := ⟨cst.B - b, by omega⟩
  have hq0 : (qOf w.1 : X.E) ^ b ≠ 0 := pow_ne_zero _ (by exact_mod_cast (qOf_pos w.1).ne')
  have e : ((qOf w.1 : X.E) ^ b)⁻¹ * ((cBof sel mu cst u : ℕ) : X.E) = (qOf w.1 : X.E) ^ j * (kB : X.E) := by
    rw [hkB, hj]
    push_cast
    rw [pow_add, mul_assoc, inv_mul_cancel_left₀ hq0]
  rw [e]
  exact (intAt_qpow3 w.1 j).mul (intAt_natCast_kernel_local_factors _ _)
end Formalism.L2.Ker

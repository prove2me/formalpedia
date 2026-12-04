-- Prove2me | solution 1 for Formalism.L2.KerInert.ISd.homL_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:59:04.522654+00:00
-- url     : https://prove2.me/submissions/a5d0aae9-0dca-4567-bb6d-29ca09ed6cff

import Definitions.hex_a7.hex_e3.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsInt
import Definitions.hex_43.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PIopIso
import Definitions.hex_b0.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PHfGen
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_5d.hex_5e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntStd
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_38.hex_03.Thm_Formalism_ELL_VeluCoordinateMaps_mem
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_6e.hex_3b.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_smul
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.ISd
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {p : ℕ} {D : D7} {N N' : ℕ}
namespace Formalism.L2.KerInert.ISd
theorem _root_.solution {L L₁ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L' L₁' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)} (a b : ℕ)
    (ha : ∀ x ∈ L₁, (a : D.host.E) • x ∈ L) (hb : ∀ y ∈ L', (b : D.host.E) • y ∈ L₁')
    {A : Matrix (Fin N') (Fin N) D.host.E} (hA : A ∈ homL D L L') :
    ((a * b : ℕ) : D.host.E) • A ∈ homL D L₁ L₁' := by
  induction hA using Submodule.span_induction with
  | mem A hA =>
    apply Submodule.subset_span
    intro x hx
    have e : (((a * b : ℕ) : D.host.E) • A).mulVec x = (b : D.host.E) • A.mulVec ((a : D.host.E) • x) := by
      rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
      push_cast
      rw [mul_comm]
    rw [e]
    exact hb _ (hA _ (ha x hx))
  | zero => rw [smul_zero]; exact zero_mem _
  | add A B _ _ hA hB => rw [smul_add]; exact add_mem hA hB
  | smul o A _ hA =>
    rw [smul_comm]
    exact Submodule.smul_mem _ o hA
end Formalism.L2.KerInert.ISd

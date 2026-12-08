-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fibreCountingData.JD.Psi_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T00:01:14.371901+00:00
-- url     : https://prove2.me/submissions/cc305257-b465-49c9-9c3e-2d7a79344c46

import Mathlib
import Definitions.hex_b6.hex_d7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataMore
import Definitions.hex_cf.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_FibreCountingDataFurther
import Theorems.hex_a3.hex_66.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_crd_phi
import Theorems.hex_ef.hex_60.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_Psi_apply
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_07.hex_df.Thm_Formalism_L2_SG_Pf_G2_exists_sub_div_mem_SP
import Theorems.hex_ed.hex_60.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memA
import Theorems.hex_42.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_JD_memB
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_SG_Pf_fibreCountingData_crd_sub
import Theorems.hex_8d.hex_62.Thm_P2M_Formalism_L2_SG_Pf_G2_jK___ne_zero_6beb2ceebc99


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix
open scoped Formalism.HermitianLattices.Ext.L3.idealPowerSpanBounds
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.fibreCountingData
open Formalism.HermitianLattices.Ext.L3 Formalism.L2.SG.Pf.Cnt Formalism.L2.SG.Pf.G2 Formalism.L2.SG.Pf.G5
variable {K F V : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
  [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {L : Submodule (𝓞 K) V} {𝔭 : Ideal (𝓞 F)} {m : ℕ}
  {b : Fin m → V} {a : Fin m → 𝓞 F}
open Formalism.L2.SG.Pf.fibreCountingData.JD
variable (J : JD h L 𝔭 b a)
include J
namespace Formalism.L2.SG.Pf.fibreCountingData.JD
theorem _root_.solution : Function.Surjective J.Psi := by
  have := J.max.isPrime
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hx := (J.memA x).1 x.2
  choose z hz using fun i => exists_sub_div_mem_SP J.max (J.ne i) (hx i)
  refine ⟨z, ?_⟩
  rw [Psi_apply, Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply,
    Submodule.coe_sub, J.memB]
  intro k
  rw [crd_sub, J.crd_phi]
  have e : jK (z k) / jK (ι (a k)) - crd h b a x k =
      -((jK (ι (a k)) * crd h b a x k - jK (z k)) / jK (ι (a k))) := by
    rw [sub_div, mul_div_cancel_left₀ _ (jK_ι_ne_zero (J.ne k))]; ring
  rw [e]
  exact neg_mem (hz k)
end Formalism.L2.SG.Pf.fibreCountingData.JD

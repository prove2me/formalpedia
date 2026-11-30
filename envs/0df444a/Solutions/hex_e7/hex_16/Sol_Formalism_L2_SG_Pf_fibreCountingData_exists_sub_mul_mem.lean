-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fibreCountingData.exists_sub_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:51:23.6298+00:00
-- url     : https://prove2.me/submissions/86f5569c-60b8-4a1c-9897-e47873f1ead2

import Mathlib
import Definitions.hex_8c.hex_66.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscEquiv
import Definitions.hex_5a.hex_63.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DiscriminantNormShapes
import Definitions.hex_e9.hex_82.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocalDensityEighth
import Definitions.hex_14.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMulMemSPOfSub
import Theorems.hex_fd.hex_90.Thm_Formalism_L2_SG_Pf_fibreCountingData_extP_pow
import Theorems.hex_46.hex_8d.Thm_Formalism_HermitianLattices_Ext_L3_HU_InP_mem_SP
import Theorems.hex_8f.hex_09.Thm_Formalism_HermitianLattices_Ext_L3_HU_mem_SP
import Theorems.hex_26.hex_14.Thm_Formalism_HermitianLattices_Ext_L3_NormLifting_exists_inv_mod
import Theorems.hex_ee.hex_8b.Thm_Formalism_L2_SG_Pf_G2_exists_inv_mod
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
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]
local notation "ι" => algebraMap (𝓞 F) (𝓞 K)
local notation "jK" => algebraMap (𝓞 K) K
namespace Formalism.L2.SG.Pf.fibreCountingData
theorem _root_.solution {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) {d : 𝓞 F} (hd : d ≠ 0) {z : 𝓞 K}
    (hz : haveI := h𝔭.isPrime; jK z / jK (ι d) ∈ HU.SP K 𝔭) (k : ℕ) :
    ∃ w : 𝓞 K, z - w * ι d ∈ extP K 𝔭 ^ k := by
  have := h𝔭.isPrime
  obtain ⟨t, ht, w, hw⟩ := HU.mem_SP.1 hz
  obtain ⟨u, hu⟩ := exists_inv_mod h𝔭 ht k
  refine ⟨ι u * w, ?_⟩
  have e : w * ι d = ι t * z := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    rw [map_mul, map_mul, hw, mul_assoc, div_mul_cancel₀ _ (jK_ι_ne_zero hd)]
  have e2 : z - ι u * w * ι d = ι (1 - t * u) * z := by
    rw [mul_assoc, e, map_sub, map_one, map_mul]; ring
  rw [e2, extP_pow]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hu)
end Formalism.L2.SG.Pf.fibreCountingData

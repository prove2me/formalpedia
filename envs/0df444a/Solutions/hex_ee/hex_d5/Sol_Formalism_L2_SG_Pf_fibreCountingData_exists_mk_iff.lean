-- Prove2me | solution 1 for Formalism.L2.SG.Pf.fibreCountingData.exists_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T09:42:27.105077+00:00
-- url     : https://prove2.me/submissions/9fab03e4-392c-464f-9426-a6f451cd1eb0

import Mathlib
import Definitions.hex_14.hex_51.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_DivMulMemSPOfSub
import Definitions.hex_5b.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_CondZIff
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_d6.hex_f4.Thm_Formalism_L2_SG_Pf_fibreCountingData_div_mem_SP_of_sub
import Theorems.hex_e7.hex_16.Thm_Formalism_L2_SG_Pf_fibreCountingData_exists_sub_mul_mem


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
variable {𝔭 : Ideal (𝓞 F)} [h𝔭 : 𝔭.IsMaximal] {k : ℕ}
local notation "mk" => Ideal.Quotient.mk (extP K 𝔭 ^ k)
namespace Formalism.L2.SG.Pf.fibreCountingData
theorem _root_.solution {d : 𝓞 F} (hd : d ≠ 0) (hk : vF 𝔭 d ≤ k) (z : 𝓞 K) :
    (∃ w : 𝓞 K ⧸ extP K 𝔭 ^ k, mk z = w * mk (ι d)) ↔ jK z / jK (ι d) ∈ HU.SP K 𝔭 := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
    have e : mk z = mk (w * ι d) := by rw [hw, map_mul]
    exact div_mem_SP_of_sub h𝔭 hd hk (Ideal.Quotient.eq.mp e)
  · intro h
    obtain ⟨w, hw⟩ := exists_sub_mul_mem h𝔭 hd h k
    refine ⟨mk w, ?_⟩
    have e : mk z = mk (w * ι d) := Ideal.Quotient.eq.mpr hw
    rw [e, map_mul]
end Formalism.L2.SG.Pf.fibreCountingData

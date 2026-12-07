-- Prove2me | solution 1 for GlobalTheory.UnipCT.conj_mem_unipSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:43:40.165505+00:00
-- url     : https://prove2.me/submissions/82f3b173-1a34-4925-87c8-403bf3b83d16

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_4c.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicUnfoldingIntegral
import Theorems.hex_15.hex_b5.Thm_P2M_GlobalTheory_UnipCT_mat_mul_inv__8cd78f72affe
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.UnipCT
theorem _root_.solution {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} (H : Plane E n n₁) (g : UA σ W.J)
    (g₁ : UA σ W₁.J) (hx : mat g *ᵥ incV F H.x = incV F H.x) (hι : mat g * incM F H.ι = incM F H.ι * mat g₁)
    (u : UA σ W.J) (hu : u ∈ unipSet σ W H) : g⁻¹ * u * g ∈ unipSet σ W H := by
  obtain ⟨hu1, hu2⟩ := hu
  have hx' : mat g⁻¹ *ᵥ incV F H.x = incV F H.x := by
    conv_lhs => rw [← hx]
    rw [Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
  have hι' : mat g⁻¹ * incM F H.ι = incM F H.ι * mat g₁⁻¹ := by
    calc mat g⁻¹ * incM F H.ι = mat g⁻¹ * (incM F H.ι * mat g₁) * mat g₁⁻¹ := by
          rw [Matrix.mul_assoc (mat g⁻¹), Matrix.mul_assoc (incM F H.ι), mat_mul_inv', Matrix.mul_one]
      _ = incM F H.ι * mat g₁⁻¹ := by
          rw [← hι, ← Matrix.mul_assoc, mat_inv_mul', Matrix.one_mul]
  refine ⟨?_, fun z => ?_⟩
  · rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hu1, hx']
  · obtain ⟨a, ha⟩ := hu2 (mat g₁ *ᵥ z)
    refine ⟨a, ?_⟩
    have e1 : mat g *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ (mat g₁ *ᵥ z) := by
      rw [Matrix.mulVec_mulVec, hι, ← Matrix.mulVec_mulVec]
    have e2 : mat g⁻¹ *ᵥ (incM F H.ι *ᵥ (mat g₁ *ᵥ z)) = incM F H.ι *ᵥ z := by
      rw [Matrix.mulVec_mulVec, hι', ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mulVec_mulVec, mat_inv_mul', Matrix.one_mulVec]
    rw [mat_mul', mat_mul', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e1, ha, Matrix.mulVec_add,
      Matrix.mulVec_smul, hx', e2]
end GlobalTheory.UnipCT

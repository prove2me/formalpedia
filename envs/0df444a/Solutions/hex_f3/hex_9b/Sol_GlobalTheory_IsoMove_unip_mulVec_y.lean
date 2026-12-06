-- Prove2me | solution 1 for GlobalTheory.IsoMove.unip_mulVec_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:31.366312+00:00
-- url     : https://prove2.me/submissions/68da854e-f49e-4ef7-bff3-a32cbf014940

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFixingVectorPreserves
import Definitions.hex_e1.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMovesYByIotaAndX
import Theorems.hex_f3.hex_7c.Thm_GlobalTheory_IsoMove_form_y_x
import Theorems.hex_f4.hex_6a.Thm_GlobalTheory_IsoMove_mulVec_y
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f0.hex_f4.Thm_GlobalTheory_FinWeil_IsHeis_skew
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_2b.hex_19.Thm_GlobalTheory_SignedHC_InCoset_lift
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_30.hex_25.Thm_GlobalTheory_UnipCT_unip_eq
import Theorems.hex_75.hex_14.Thm_GlobalTheory_UnipLine_mulVec_y
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IsoMove
namespace GlobalTheory.IsoMove
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ r' s' : ℕ), IsCMExt F E σ → W.IsSkew σ B r' s' →
    H'.IsAdapted σ B W W₁ i₀ i₁ → ∀ u ∈ unip σ W H', ∃ (z : Fin d₁ → AE F E) (β : AE F E),
      mat u *ᵥ incV F H'.y = incV F H'.y + incM F H'.ι *ᵥ z + β • incV F H'.x := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' i₀ i₁ r' s' hcm hW hH u hu
  have hσ : ∀ e, σ (σ e) = e := by
    intro e
    obtain ⟨_, _, _, hτ⟩ := hcm
    let τ : E →+* ℂ := (IsAlgClosed.lift : E →ₐ[ℚ] ℂ).toRingHom
    apply τ.injective
    rw [hτ, hτ, star_star]
  rw [GlobalTheory.UnipCT.unip_eq] at hu
  have hyx : form σ W.J H'.y H'.x ≠ 0 := by
    rw [form_y_x hσ hW.skew hH]; exact neg_ne_zero.2 one_ne_zero
  obtain ⟨c, z₀, h⟩ := mulVec_y hH hW.lat hyx u hu.1
  exact ⟨z₀, c, by rw [h]; abel⟩
end GlobalTheory.IsoMove

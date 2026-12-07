-- Prove2me | solution 1 for GlobalTheory.T.adelic_automorphism_measure_scaling
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:22.284773+00:00
-- url     : https://prove2.me/submissions/02837ef3-0fc9-4d75-9527-a9ad68373b26

import Mathlib
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScaling
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_cc.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScalingStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e9.hex_c4.Thm_GlobalTheory_LeviModulus_modulus_levi
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (b : ℕ) (J₁ : Matrix (Fin b) (Fin b) E), J₁.det ≠ 0 → ∀ (l : (AE F E)ˣ) (g₀ : UA σ J₁)
    [IsTopologicalAddGroup (Fin b → AE F E)] [LocallyCompactSpace (Fin b → AE F E)] [MeasurableSpace (Fin b → AE F E)]
    [BorelSpace (Fin b → AE F E)] (A : (Fin b → AE F E) ≃ₜ+ (Fin b → AE F E)),
    (∀ a, A a = l.1 • ((mat g₀⁻¹)ᵀ *ᵥ a)) → addEquivAddHaarChar A = absE F E l ^ b := by
  first | exact @GlobalTheory.LeviModulus.modulus_levi | exact GlobalTheory.LeviModulus.modulus_levi | (intros; apply GlobalTheory.LeviModulus.modulus_levi <;> assumption)
end _root_.GlobalTheory.T

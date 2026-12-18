-- Prove2me | solution 1 for GlobalTheory.T.theta_lift_linear_combination
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T03:38:41.765481+00:00
-- url     : https://prove2.me/submissions/f22f73fc-9e86-4546-aeec-2c0e8dae361d

import Mathlib
import Definitions.hex_55.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombination
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_02.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLinearCombinationStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_75.hex_c8.Thm_GlobalTheory_ThKSmallLin_smallI_add_smul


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
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ Φ ∈ G.M'.So B.ψ B.τ₁, ∀ Ψ ∈ G.M'.So B.ψ B.τ₁, ∀ (c : ℂ) (h : UA σ G.W.J),
      G.M'.I om' (Φ + c • Ψ) h = G.M'.I om' Φ h + c * G.M'.I om' Ψ h := by
  first | exact @GlobalTheory.ThKSmallLin.smallI_add_smul | exact GlobalTheory.ThKSmallLin.smallI_add_smul | (intros; apply GlobalTheory.ThKSmallLin.smallI_add_smul <;> assumption)
end _root_.GlobalTheory.T

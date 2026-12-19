-- Prove2me | solution 1 for GlobalTheory.T.config_b_unipotent_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T13:24:39.584428+00:00
-- url     : https://prove2.me/submissions/3bd4599a-6980-4b17-bb3d-8426387502a8

import Mathlib
import Definitions.hex_bc.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluation
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_f0.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBUnipotentEvaluationStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_13.hex_56.Thm_GlobalTheory_ThK_EvUnipB_unip_inv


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b)
    (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ u ∈ unip σ G.V' H, ∀ Φ ∈ schA F (Fin (b + 2) × Fin (a + (b + 2))), e' (om' (u, 1) Φ) = e' Φ := by
  first | exact @GlobalTheory.ThK.EvUnipB.unip_inv | exact GlobalTheory.ThK.EvUnipB.unip_inv | (intros; apply GlobalTheory.ThK.EvUnipB.unip_inv <;> assumption)
end _root_.GlobalTheory.T

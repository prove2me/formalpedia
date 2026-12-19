-- Prove2me | solution 1 for GlobalTheory.T.config_A_local_part_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T13:47:28.478383+00:00
-- url     : https://prove2.me/submissions/c99c7c0c-fb55-49ac-8a4f-bb24aa6b4d11

import Mathlib
import Definitions.hex_95.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartTheta
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_09.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartThetaStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_be.hex_b7.Thm_GlobalTheory_ThK_InfUnipA_infUnipA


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
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, IsLocPart G.M G₁.M e ei ev →
    ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W),
    IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ u ∈ unip σ G.V H, u ∈ UAt σ G.V (evI F) → ∀ f : SInf F (Fin (b + 2) × Fin (b + 2 + a')),
      ei (locOpInf (om (u, 1)) f) = ei f := by
  first | exact @GlobalTheory.ThK.InfUnipA.infUnipA | exact GlobalTheory.ThK.InfUnipA.infUnipA | (intros; apply GlobalTheory.ThK.InfUnipA.infUnipA <;> assumption)
end _root_.GlobalTheory.T

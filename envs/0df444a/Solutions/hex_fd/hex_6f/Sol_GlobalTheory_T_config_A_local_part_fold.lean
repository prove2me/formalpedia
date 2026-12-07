-- Prove2me | solution 1 for GlobalTheory.T.config_A_local_part_fold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:05.569427+00:00
-- url     : https://prove2.me/submissions/7b315f07-518f-4d9c-92a5-c6876958f153

import Mathlib
import Definitions.hex_15.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFold
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_04.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalPartFoldStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_4d.hex_ca.Thm_GlobalTheory_ThK_LemF_InfMove_weil_moves_rho_inf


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
    ∀ g ∈ UAt σ G.V (evI F), ∀ (w : Matrix (Fin (b + 2)) (Fin (b + 2 + a')) (AE F E)) (f : SInf F (Fin (b + 2) × Fin (b + 2 + a'))),
      locOpInf (om (g, 1)) (locOpInf (G.M.co.rho B.ψ (partInf F w)) f) =
        locOpInf (G.M.co.rho B.ψ (partInf F (actAB (cA σ) ((g, 1) : UA σ G.V.J × UA σ G.W.J) w))) (locOpInf (om (g, 1)) f) := by
  first | exact @GlobalTheory.ThK.LemF.InfMove.weil_moves_rho_inf | exact GlobalTheory.ThK.LemF.InfMove.weil_moves_rho_inf | (intros; apply GlobalTheory.ThK.LemF.InfMove.weil_moves_rho_inf <;> assumption)
end _root_.GlobalTheory.T

-- Prove2me | solution 1 for GlobalTheory.T.local_stabilizer_locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:21:32.826431+00:00
-- url     : https://prove2.me/submissions/73ad5130-6e59-4cca-9776-5580afae8ffd

import Mathlib
import Definitions.hex_4d.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstant
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_cd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalStabilizerLocallyConstantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_ThK_LemF_compact_locConst_KAt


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W)
    (om' : Rep σ G.V' G.W), IsTriple B G X om om' → ∀ K : Subgroup (UA σ G.V'.J), IsStab B K → ∀ v : Pl F,
    CompactSpace (KAt K (evFin F v)) ∧ ∀ φ ∈ SB (Fin a' × Fin (a + a') → Fv F v),
      IsLocallyConstant (fun k : KAt K (evFin F v) => locOp v (om' (k.1, 1)) φ) := by
  first | exact @GlobalTheory.ThK.LemF.compact_locConst_KAt | exact GlobalTheory.ThK.LemF.compact_locConst_KAt | (intros; apply GlobalTheory.ThK.LemF.compact_locConst_KAt <;> assumption)
end _root_.GlobalTheory.T

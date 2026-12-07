-- Prove2me | solution 1 for GlobalTheory.T.local_compact_subgroup_topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:17:06.883109+00:00
-- url     : https://prove2.me/submissions/bb8b17cb-c501-48cd-9b63-e97585cb55db

import Mathlib
import Definitions.hex_54.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactSubgroupTopology
import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_8b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCompactSubgroupTopologyStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b4.hex_3e.Thm_GlobalTheory_ThK_LemF_QuotInv_KAtCompact_kAt_compact_secondCountable_t2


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
open GlobalTheory.ThK.LemF.QuotInv
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ (K : Subgroup (UA σ G.V.J)), IsStab B K →
    CompactSpace (KAt K (evFin F v)) ∧ SecondCountableTopology (KAt K (evFin F v)) ∧ T2Space (KAt K (evFin F v)) := by
  first | exact @GlobalTheory.ThK.LemF.QuotInv.KAtCompact.kAt_compact_secondCountable_t2 | exact GlobalTheory.ThK.LemF.QuotInv.KAtCompact.kAt_compact_secondCountable_t2 | (intros; apply GlobalTheory.ThK.LemF.QuotInv.KAtCompact.kAt_compact_secondCountable_t2 <;> assumption)
end _root_.GlobalTheory.T

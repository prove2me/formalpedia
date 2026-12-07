-- Prove2me | solution 1 for GlobalTheory.T.infRel_schwartz_operator_unique_up_to_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T00:29:02.375188+00:00
-- url     : https://prove2.me/submissions/70358a59-fc20-40e6-88ba-7d4a0639e03f

import Mathlib
import Definitions.hex_08.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzOperatorIntertwines
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_22.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRelAlt
import Definitions.hex_ff.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBSchwartzOperatorIntertwinesStatement
import Theorems.hex_7c.hex_ed.Thm_GlobalTheory_ArchSchB_infRelB_proportional
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ) (G : Geo σ a (b + 2)) (G₁ : Geo σ a b)
    (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ T T' : SInf F (Fin (b + 2) × Fin (a + (b + 2))) →L[ℂ] SInf F (Fin b × Fin (a + b)), T ≠ 0 →
    GlobalTheory.ThK.EvUniqB.InfRel B G.M' G₁.M' H.ι H'.ι (isoB H H') T → GlobalTheory.ThK.EvUniqB.InfRel B G.M' G₁.M' H.ι H'.ι (isoB H H') T' →
    ∃ c : ℂ, T' = c • T := by
  first | exact @GlobalTheory.ArchSchB.infRelB_proportional | exact GlobalTheory.ArchSchB.infRelB_proportional | (intros; apply GlobalTheory.ArchSchB.infRelB_proportional <;> assumption)
end _root_.GlobalTheory.T

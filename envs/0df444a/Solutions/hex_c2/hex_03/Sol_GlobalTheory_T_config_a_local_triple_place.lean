-- Prove2me | solution 1 for GlobalTheory.T.config_a_local_triple_place
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T12:42:46.835069+00:00
-- url     : https://prove2.me/submissions/7fd64547-06ff-4659-bb31-b22819f8a744

import Mathlib
import Definitions.hex_e1.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlace
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_18.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigALocalTriplePlaceStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_92.hex_49.Thm_GlobalTheory_SiegelDense_unip
import Theorems.hex_df.hex_66.Thm_GlobalTheory_ThK_ShiftUnip_shiftUnip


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
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ ei ev, GlobalTheory.ThK.LemF.IsLocPart G.M G₁.M e ei ev →
    ∀ X om om', IsTriple B G X om om' → ∀ v : Pl F, ∀ u ∈ unip σ G.W H', ∀ l : (AE F E)ˣ,
    ∀ φ ∈ SB (Fin (b + 2) × Fin (b + 2 + a') → Fv F v),
      ev v (locOp v (G.M.co.rho B.ψ (partFin v (shiftA H H' l * (mat u)ᵀ))) φ) =
        ev v (locOp v (G.M.co.rho B.ψ (partFin v (shiftA H H' l))) φ) := by
  first | exact @GlobalTheory.ThK.ShiftUnip.shiftUnip | exact GlobalTheory.ThK.ShiftUnip.shiftUnip | (intros; apply GlobalTheory.ThK.ShiftUnip.shiftUnip <;> assumption)
end _root_.GlobalTheory.T

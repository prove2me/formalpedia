-- Prove2me | solution 1 for GlobalTheory.T.config_A_triple_theta_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T13:33:12.485304+00:00
-- url     : https://prove2.me/submissions/0f0f7668-05e7-4b03-8241-671c32282a2f

import Mathlib
import Definitions.hex_8d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLift
import Mathlib
import Definitions.hex_c1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocPart
import Definitions.hex_cb.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsLocIsoRefl
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InsP
import Definitions.hex_dd.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleThetaLiftStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_71.hex_1a.Thm_GlobalTheory_EvZeroCoords_coords_evZero
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes ValuativeRel
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.StdPairCone GlobalTheory.EvZeroStd
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b)
    (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' → ∀ (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W)
    (om₁ : Rep σ G₁.V G₁.W) (om₁' : Rep σ G₁.V' G₁.W), IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ v : B.P,
      (∀ z : Matrix (Fin a') (Fin (b + a')) (AE F E),
        GlobalTheory.FlipMatch.coX (B.τ v) (G.V'.bas v) (G.W.bas v) (incM F (1 : Matrix (Fin a') (Fin a') E) * z * (incM F H'.ι)ᵀ) =
                     GlobalTheory.FlipMatch.coX (B.τ v) (G₁.V'.bas v) (G₁.W.bas v) z * (insP (Fv F v) b a')ᵀ ∧
        GlobalTheory.FlipMatch.coY σ G.V' G.W (B.τ v) (G.V'.bas v) (G.W.bas v)
                     (incM F (1 : Matrix (Fin a') (Fin a') E) * z * (incM F H'.ι)ᵀ) =
          GlobalTheory.FlipMatch.coY σ G₁.V' G₁.W (B.τ v) (G₁.V'.bas v) (G₁.W.bas v) z * (insP (Fv F v) b a')ᵀ) ∧
      ∀ s r : Fin a' → Fv F v, ∃ y : Fin a' → AE F E, At (evFin F v) (Matrix.vecMulVec y (incV F H'.x)) ∧
        GlobalTheory.FlipMatch.coX (B.τ v) (G.V'.bas v) (G.W.bas v) (Matrix.vecMulVec y (incV F H'.x)) =
          Matrix.vecMulVec s (Pi.single 0 1) ∧
        GlobalTheory.FlipMatch.coY σ G.V' G.W (B.τ v) (G.V'.bas v) (G.W.bas v) (Matrix.vecMulVec y (incV F H'.x)) =
          Matrix.vecMulVec r (Pi.single ⟨b + 1, by omega⟩ 1) := by
  first | exact @GlobalTheory.EvZeroCoords.coords_evZero | exact GlobalTheory.EvZeroCoords.coords_evZero | (intros; apply GlobalTheory.EvZeroCoords.coords_evZero <;> assumption)
end _root_.GlobalTheory.T

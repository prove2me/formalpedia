-- Prove2me | solution 1 for GlobalTheory.T.matched_theta_integral_rational_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T11:33:20.023526+00:00
-- url     : https://prove2.me/submissions/0403475d-fd12-4860-bc17-584eadfce67a

import Mathlib
import Definitions.hex_99.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariant
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ac.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftDef
import Definitions.hex_9a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaIntegralRationalInvariantStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a9.hex_61.Thm_GlobalTheory_ThK_LiftConstLeft_thLift_rat_left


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LiftConst
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E)
    (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf →
    ∀ Φ₁' ∈ G.M'.So B.ψ B.τ₁, ∀ (μ : Measure (UA σ G.W.J)) (𝓕 : Set (UA σ G.W.J)) (f : UA σ G.W.J → ℂ),
      ∀ γ ∈ ratU σ G.V'.J, ∀ g, thLift om' Φ₁' μ 𝓕 f (γ * g) = thLift om' Φ₁' μ 𝓕 f g := by
  first | exact @GlobalTheory.ThK.LiftConstLeft.thLift_rat_left | exact GlobalTheory.ThK.LiftConstLeft.thLift_rat_left | (intros; apply GlobalTheory.ThK.LiftConstLeft.thLift_rat_left <;> assumption)
end _root_.GlobalTheory.T

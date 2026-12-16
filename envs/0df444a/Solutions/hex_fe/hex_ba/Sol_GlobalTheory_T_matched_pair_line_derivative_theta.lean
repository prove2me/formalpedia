-- Prove2me | solution 1 for GlobalTheory.T.matched_pair_line_derivative_theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:02:29.630388+00:00
-- url     : https://prove2.me/submissions/99bf75f5-1a43-4d00-8859-3dd899e60fe7

import Mathlib
import Definitions.hex_ae.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeTheta
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a1.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairLineDerivativeThetaStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_31.hex_dd.Thm_GlobalTheory_ThetaOrbit_orbit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Filter Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W) (R : RealMaps F a a') (Rf : FinMaps F a a'), IsMatched B G X om om' R Rf → ∀ γ ∈ Lines σ G.W, ∀ Φ ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁, ∀ Φ₁ : (Fin a' × Fin (a + a') → AF F) → ℂ, (∀ x, HasDerivAt (fun t : ℝ => om' (1, γ (Multiplicative.ofAdd t)) Φ x) (Φ₁ x) 0) → ∃ (m : ℕ) (φ : Fin m → (Fin a' × Fin (a + a') → Af F) → ℂ) (f : ℝ → Fin m → SInf F (Fin a' × Fin (a + a'))) (f₁ : Fin m → SInf F (Fin a' × Fin (a + a'))), (∀ i, φ i ∈ SB (Fin a' × Fin (a + a') → Af F)) ∧ (∀ t : ℝ, om' (1, γ (Multiplicative.ofAdd t)) Φ = ∑ i, pureA F (f t i) (φ i)) ∧ Φ₁ = ∑ i, pureA F (f₁ i) (φ i) ∧ ∀ i, Tendsto (fun t : ℝ => t⁻¹ • (f t i - f 0 i)) (𝓝[≠] 0) (𝓝 (f₁ i)) := by
  first | exact @GlobalTheory.ThetaOrbit.orbit | exact GlobalTheory.ThetaOrbit.orbit | (intros; apply GlobalTheory.ThetaOrbit.orbit <;> assumption)
end _root_.GlobalTheory.T

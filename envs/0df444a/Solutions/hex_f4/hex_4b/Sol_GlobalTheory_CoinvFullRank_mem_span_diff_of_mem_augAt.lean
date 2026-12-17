-- Prove2me | solution 1 for GlobalTheory.CoinvFullRank.mem_span_diff_of_mem_augAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:04:29.665121+00:00
-- url     : https://prove2.me/submissions/5f005fff-7e2c-4ed3-80b1-37f05f8e9505

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_c8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarGlHaarIntegralStatement
import Definitions.hex_36.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarSpanGlIntegralStatement
import Definitions.hex_2d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugmentedSpanTranslateGenerators
import Theorems.hex_cc.hex_ce.Thm_GlobalTheory_T_linear_bar_gl_haar_integral
import Theorems.hex_2a.hex_d7.Thm_GlobalTheory_T_linear_bar_span_gl_integral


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
open scoped Classical
open GlobalTheory GlobalTheory.CoinvFullRank
namespace GlobalTheory.CoinvFullRank
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    (a a' : ℕ) (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ x ∈ augAt om' B.v₁, x ∈ Submodule.span ℂ (G.M'.SoLoc B.ψ B.τ₁) →
      x ∈ Submodule.span ℂ {y | ∃ g ∈ UAt σ G.V' (evFin F B.v₁), ∃ ψ ∈ G.M'.SoLoc B.ψ B.τ₁, ∃ ψ' ∈ G.M'.SoLoc B.ψ B.τ₁,
        Acts (evFin F B.v₁) (om' (g, 1)) ψ ψ' ∧ y = ψ' - ψ} := by
  intro hK F E _ _ _ _ _ σ B a a' G X om om' hT x hx hxS
  by_cases hS : ∃ ψ, ψ ∈ G.M'.SoLoc B.ψ B.τ₁
  · obtain ⟨ψ, -, ι, hι, -⟩ := hS
    exact GlobalTheory.T.linear_bar_span_gl_integral hK F E σ B a a' G X om om' hT ι hι x hxS
      (fun μ _ Y hY => GlobalTheory.T.linear_bar_gl_haar_integral hK F E σ B a a' G X om om' hT ι hι μ x hx Y hY)
  · have h0 : G.M'.SoLoc B.ψ B.τ₁ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun ψ h => hS ⟨ψ, h⟩
    rw [h0, Submodule.span_empty, Submodule.mem_bot] at hxS
    subst hxS
    exact zero_mem _
end GlobalTheory.CoinvFullRank

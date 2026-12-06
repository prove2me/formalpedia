-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.pol_finite
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:11:47.524289+00:00
-- url     : https://prove2.me/submissions/070b300f-a765-493a-b009-a8a72588bea4

import Mathlib
import Definitions.hex_15.hex_74.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HodgeTateFromSandwich
import Definitions.hex_c0.hex_36.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInvL
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_bc.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_SchwartzLogDerivLinearGaussian
import Definitions.hex_5b.hex_58.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfForallNhds
import Definitions.hex_95.hex_83.Def_Development_WeilBound_ThetaLifts_LatticeBasics_RealInv
import Theorems.hex_71.hex_82.Thm_GlobalTheory_ThK_Dbl_Dense_actsD_dop
import Theorems.hex_33.hex_a0.Thm_GlobalTheory_ThK_Dbl_Dense_at_act
import Theorems.hex_f4.hex_1c.Thm_GlobalTheory_ThK_Dbl_Dense_exists_dop_fin
import Theorems.hex_65.hex_6b.Thm_GlobalTheory_ThK_Dbl_Dense_inter
import Theorems.hex_9b.hex_70.Thm_GlobalTheory_ThK_Dbl_Dense_vacSp_fin
import Theorems.hex_fd.hex_71.Thm_GlobalTheory_ThK_Dbl_Dense_vacSp_map
import Theorems.hex_eb.hex_7e.Thm_P2M_GlobalTheory_ThK_Dbl_Dense_actsD_unique__f6607959fa3b
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal ENNReal Matrix Classical SchwartzMap
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.ThK.Dbl.Dense
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n d : ℕ} {X : Spc F E n} {W : Spc F E d}
variable {M : Model σ X W} {ψ : AddChar (AF F) ℂ} {om : Rep σ X W}
theorem solution (h : IsCMExt F E σ) (hψ : IsStd ψ) (hs : IsSplitting (adeleClass F) ψ M.co (actAB (cA σ)) om)
    (τ : ∀ w : InfinitePlace F, EmbOver E w) {f} (hf : f ∈ M.Pol ψ τ) :
    ∃ N : Submodule ℂ (SInf F (Fin n × Fin d)), FiniteDimensional ℂ N ∧ f ∈ N ∧
      ∀ k ∈ KInf σ X τ, ∀ A, Impl om (k, 1) A → ∀ g ∈ N, A g ∈ N := by
  let S : Submodule ℂ (SInf F (Fin n × Fin d)) :=
    { carrier := {f | ∃ N : Submodule ℂ (SInf F (Fin n × Fin d)), FiniteDimensional ℂ N ∧ f ∈ N ∧
        ∀ k ∈ KInf σ X τ, ∀ A, Impl om (k, 1) A → ∀ g ∈ N, A g ∈ N}
      zero_mem' := ⟨⊥, inferInstance, zero_mem _, fun k _ A _ g hg => by rw [(Submodule.mem_bot ℂ).1 hg, map_zero]; exact zero_mem _⟩
      add_mem' := by
        rintro f g ⟨N, _, h1, h2⟩ ⟨N', _, h1', h2'⟩
        refine ⟨N ⊔ N', inferInstance, Submodule.add_mem_sup h1 h1', fun k hk A hA g hg => ?_⟩
        obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hg
        rw [map_add]
        exact Submodule.add_mem_sup (h2 k hk A hA x hx) (h2' k hk A hA y hy)
      smul_mem' := fun c f ⟨N, h0, h1, h2⟩ => ⟨N, h0, N.smul_mem c h1, h2⟩ }
  refine (sInf_le (a := S) ⟨fun f₀ ⟨ε, hε⟩ => ?_, fun u hu g ⟨N, h0, h1, h2⟩ g₁ hg => ?_⟩ : M.Pol ψ τ ≤ S) hf
  · exact ⟨vacSp M τ ε, vacSp_fin h M τ ε, fun u u' hu hu' e => hε u u' hu hu' e _ _ (actsD_dop M hψ hu f₀)
      (actsD_dop M hψ hu' f₀), fun k hk A hA g hg => vacSp_map hψ hs hk hA hg⟩
  · obtain ⟨N', h3, h4⟩ := exists_dop_fin N
    refine ⟨Submodule.span ℂ {z | ∃ v, At (evI F) v ∧ ∃ x ∈ N, z = dop (aOf M v) (lOf M v) x},
      Submodule.finiteDimensional_of_le (S₂ := N') (Submodule.span_le.2 ?_),
      Submodule.subset_span ⟨u, hu, g, h1, actsD_unique' M hψ hu hg⟩, fun k hk A hA z hz => ?_⟩
    · rintro _ ⟨v, -, x, hx, rfl⟩
      exact h4 _ _ x hx
    · refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap A.toLinearMap (Submodule.span ℂ
        {z | ∃ v, At (evI F) v ∧ ∃ x ∈ N, z = dop (aOf M v) (lOf M v) x}))).2 ?_ hz)
      rintro _ ⟨v, hv, x, hx, rfl⟩
      exact Submodule.subset_span ⟨_, at_act _ hv, _, h2 k hk A hA x hx, inter hψ hs hA hv x⟩

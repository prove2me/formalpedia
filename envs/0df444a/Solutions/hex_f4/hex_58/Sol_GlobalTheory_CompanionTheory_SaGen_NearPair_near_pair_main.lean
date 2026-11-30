-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.near_pair_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:56:56.386821+00:00
-- url     : https://prove2.me/submissions/cd3b16c8-bd72-49c3-b033-fb38b2b45223

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby
import Theorems.hex_b0.hex_f9.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_exists_inv_near
import Theorems.hex_a6.hex_3e.Thm_P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_sigR_invol__3d96aa941993
import Theorems.hex_ef.hex_30.Thm_P2M_GlobalTheory_CompanionTheory_SaGen_NearPair_continuous_sigR__4ebfaef67fb2
import Theorems.hex_d1.hex_76.Thm_GlobalTheory_CompanionTheory_SaGen_NearPair_near_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.NearPair
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ {K : Type} [NontriviallyNormedField K] [Algebra F K] (a₀ b₀ : Fin M → K ⊗[F] E) (x : HA K σ J), IsQPairOf (sigR K σ) (JR K J) a₀ b₀ ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) → ∀ V ∈ nhds x, ∀ᶠ p in nhds (a₀, b₀), ∃ x' ∈ V, IsQPairOf (sigR K σ) (JR K J) p.1 p.2 ((HA.mat K σ J x').1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) := by
  intro F E _ _ _ _ _ σ hCM M J hJ K _ _ a₀ b₀ x hx V hV
  haveI : Module.Finite F E := Module.finite_of_finrank_pos (by rw [hCM.2.2.1]; norm_num)
  haveI : IsModuleTopology K (K ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (K ⊗[F] E) := IsModuleTopology.isTopologicalRing K _
  have hσ : ∀ x, σ (σ x) = x := by
    intro y
    obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
    apply τ.injective
    rw [hCM.2.2.2, hCM.2.2.2, star_star]
  exact near_core (sigR K σ) (sigR_invol' σ hσ K) (continuous_sigR' σ K) (JR (F := F) K J)
    (fun i j => map_mem_HermR K σ J hJ.1 i j) (fun u₀ hu => exists_inv_near (K := K) u₀ hu) a₀ b₀ x hx V hV
end GlobalTheory.CompanionTheory.SaGen.NearPair

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.NearPair.near_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:58:48.102346+00:00
-- url     : https://prove2.me/submissions/9bd50f92-5321-4351-94a8-a488bd7736bc

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_a0.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryQuadraticPairPerturbNearby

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
variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {M : ℕ}
namespace GlobalTheory.CompanionTheory.SaGen.NearPair
theorem _root_.solution {P : Type} [TopologicalSpace P] (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
    (x : Formalism.UG.UJ c Jm) (V : Set (Formalism.UG.UJ c Jm)) (hV : V ∈ 𝓝 x) (X Y : P → Matrix (Fin M) (Fin M) R) (p₀ : P)
    (hXC : ContinuousAt X p₀) (hYC : ContinuousAt Y p₀)
    (hX0 : X p₀ = ((x.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R)) (hXY0 : X p₀ * Y p₀ = 1)
    (hfac : ∀ᶠ p in 𝓝 p₀, X p * Y p = 1 ∧ Y p * X p = 1 ∧ Formalism.UG.cT c (X p) * Jm * X p = Jm) :
    ∀ᶠ p in 𝓝 p₀, ∃ x' ∈ V, ((x'.1 : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) = X p := by
  have hY0 : Y p₀ = (((x.1)⁻¹ : GL (Fin M) R) : Matrix (Fin M) (Fin M) R) := by
    symm
    apply Units.inv_eq_of_mul_eq_one_right
    rw [← hX0, hXY0]
  let emb : Formalism.UG.UJ c Jm → Matrix (Fin M) (Fin M) R × (Matrix (Fin M) (Fin M) R)ᵐᵒᵖ :=
    fun y => Units.embedProduct _ y.1
  have hemb : Topology.IsInducing emb :=
    (Units.isEmbedding_embedProduct (M := Matrix (Fin M) (Fin M) R)).isInducing.comp
      Topology.IsInducing.subtypeVal
  have hV' : V ∈ Filter.comap emb (𝓝 (emb x)) := by
    rw [← hemb.nhds_eq_comap]
    exact hV
  obtain ⟨W, hW, hWV⟩ := Filter.mem_comap.1 hV'
  have hΦ : ContinuousAt (fun p => (X p, MulOpposite.op (Y p))) p₀ :=
    hXC.prodMk (MulOpposite.continuous_op.continuousAt.comp hYC)
  have hΦ0 : (X p₀, MulOpposite.op (Y p₀)) = emb x := by
    rw [hX0, hY0]
    rfl
  have E3 : ∀ᶠ p in 𝓝 p₀, (X p, MulOpposite.op (Y p)) ∈ W :=
    hΦ.eventually (show ∀ᶠ y in 𝓝 (X p₀, MulOpposite.op (Y p₀)), y ∈ W by rw [hΦ0]; exact hW)
  filter_upwards [E3, hfac] with p h3 ⟨f1, f2, f3⟩
  exact ⟨⟨⟨X p, Y p, f1, f2⟩, f3⟩, hWV h3, rfl⟩
end GlobalTheory.CompanionTheory.SaGen.NearPair

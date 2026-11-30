-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_centralizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:31:35.765935+00:00
-- url     : https://prove2.me/submissions/09f78b09-0e6f-4d75-bf19-a4532a21ccf6

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Theorems.hex_a1.hex_f0.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_hom
import Theorems.hex_94.hex_f8.Thm_GlobalTheory_FiniteLengthCommutant_wellFounded_of_bounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteLengthCommutant
namespace GlobalTheory.FiniteLengthCommutant
theorem _root_.solution : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (Module.End ℂ V)),
    Module.rank ℂ V ≤ Cardinal.aleph0 →
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ V), StrictMono N → (∀ i, ∀ s ∈ S, ∀ x ∈ N i, s x ∈ N i) → m ≤ L) →
    FiniteDimensional ℂ (Subalgebra.centralizer ℂ S) := by
  intro V _ _ S hr ⟨L, hL⟩
  let R := Algebra.adjoin ℂ S
  obtain ⟨h1, h2⟩ := wellFounded_of_bounded (α := Submodule R V) L fun m N hN =>
    hL m (fun i => (N i).restrictScalars ℂ)
      (fun i j hij => (Submodule.restrictScalarsEmbedding ℂ R V).strictMono (hN hij))
      (fun i s hs x hx => (N i).smul_mem (⟨s, Algebra.subset_adjoin hs⟩ : R) hx)
  have hfl : IsFiniteLength R V := isFiniteLength_iff_isNoetherian_isArtinian.2 ⟨isNoetherian_iff'.2 h2, h1⟩
  haveI := finiteDimensional_hom (R := R) V hfl V hfl hr
  have hcomm : ∀ T : Subalgebra.centralizer ℂ S, ∀ r : R, T.1 * r.1 = r.1 * T.1 := by
    intro T r
    have : R ≤ Subalgebra.centralizer ℂ {T.1} := Algebra.adjoin_le fun s hs t ht => by
      rw [Set.mem_singleton_iff.1 ht]; exact (T.2 s hs).symm
    exact this r.2 _ rfl
  let Φ : Subalgebra.centralizer ℂ S →ₗ[ℂ] (V →ₗ[R] V) :=
    { toFun := fun T => { toFun := T.1, map_add' := map_add _,
                          map_smul' := fun r x => congrArg (fun u : Module.End ℂ V => u x) (hcomm T r) }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective Φ fun T U h => Subtype.ext (LinearMap.ext fun x => ?_)
  exact congrArg (fun u : V →ₗ[R] V => u x) h
end GlobalTheory.FiniteLengthCommutant

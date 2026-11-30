-- Prove2me | solution 1 for GlobalTheory.FiniteLengthCommutant.finiteDimensional_span_commutant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:05:38.851109+00:00
-- url     : https://prove2.me/submissions/3347fbcd-7402-4417-8834-f6be941c04d4

import Mathlib
import Definitions.hex_12.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalSpanCommutant
import Theorems.hex_ce.hex_4b.Thm_GlobalTheory_FiniteLengthCommutant_finiteDimensional_centralizer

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
theorem _root_.solution (V : Type) [AddCommGroup V] [Module ℂ V] (S : Set (Module.End ℂ V))
    (hr : Module.rank ℂ V ≤ Cardinal.aleph0)
    (hL : ∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ V), StrictMono N → (∀ i, ∀ s ∈ S, ∀ x ∈ N i, s x ∈ N i) → m ≤ L)
    (v : V) :
    FiniteDimensional ℂ (Submodule.span ℂ {w : V | ∃ T : Module.End ℂ V, (∀ s ∈ S, s * T = T * s) ∧ T v = w}) := by
  haveI := finiteDimensional_centralizer V S hr hL
  let ev : Subalgebra.centralizer ℂ S →ₗ[ℂ] V :=
    { toFun := fun T => T.1 v, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Submodule.finiteDimensional_of_le (S₂ := LinearMap.range ev) (Submodule.span_le.2 ?_)
  rintro _ ⟨T, hT, rfl⟩
  exact ⟨⟨T, hT⟩, rfl⟩
end GlobalTheory.FiniteLengthCommutant

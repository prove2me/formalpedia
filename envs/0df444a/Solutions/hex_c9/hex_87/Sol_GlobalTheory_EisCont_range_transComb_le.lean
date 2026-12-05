-- Prove2me | solution 1 for GlobalTheory.EisCont.range_transComb_le
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:59:49.555246+00:00
-- url     : https://prove2.me/submissions/009be7ae-a29d-4b83-827a-a5956811f342

import Mathlib
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_78.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedKFiniteFiniteDimensional

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal
open GlobalTheory.Doubling
noncomputable section
open GlobalTheory GlobalTheory.EisCont
theorem solution {G : Type} [Group G] (K : Subgroup G) (φ : G → ℂ) :
    LinearMap.range (transComb K φ) ≤ kSpan K φ := by
  have portHelper {G : Type} [Group G] (K : Subgroup G) (ψ : G → ℂ) (c : K →₀ ℂ) (g : G) :
      transComb K ψ c g = c.sum fun k z => z * ψ (g * k) := by
    simp [transComb, Finsupp.lsum_apply, Finsupp.sum, Finset.sum_apply]
  rintro _ ⟨c, rfl⟩
  have : transComb K φ c = c.sum fun k z => z • fun g => φ (g * k) := by
    ext g; rw [portHelper]; simp [Finsupp.sum, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i : G), i.2, rfl⟩)

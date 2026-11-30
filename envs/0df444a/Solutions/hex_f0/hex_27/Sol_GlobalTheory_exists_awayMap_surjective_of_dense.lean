-- Prove2me | solution 1 for GlobalTheory.exists_awayMap_surjective_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:53:57.77675+00:00
-- url     : https://prove2.me/submissions/9dfaedd9-5b7d-470a-bf2a-fa7b08ae5f71

import Mathlib
import Definitions.hex_8c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSmulMemRangeOfSurjectiveBaseChange
import Theorems.hex_00.hex_33.Thm_GlobalTheory_exists_pow_smul_mem_range_of_dense

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Submodule TensorProduct
open GlobalTheory
open GenericFreeness
variable (R : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable {R} {A₀ : Type*} [CommRing A₀] [Algebra R A₀] [Algebra.FiniteType R A₀]
  {A : Type*} [CommRing A] [Algebra R A] [Algebra.FiniteType R A] (φ : A₀ →ₐ[R] A)
namespace GlobalTheory
theorem _root_.solution {D : Set (PrimeSpectrum R)} (hD : Dense D)
    (h : ∀ x ∈ D, Function.Surjective (Algebra.TensorProduct.map
      (AlgHom.id x.asIdeal.ResidueField x.asIdeal.ResidueField) φ)) :
    ∃ a : R, a ≠ 0 ∧
      Function.Surjective (Localization.awayMap (φ : A₀ →+* A) (algebraMap R A₀ a)) := by
  obtain ⟨a, ha0, ha⟩ := exists_pow_smul_mem_range_of_dense φ hD h
  refine ⟨a, ha0, Localization.awayMap_surjective_iff.2 fun y => ?_⟩
  obtain ⟨n, x, hx⟩ := ha y
  exact ⟨x, n, by simp [hx, Algebra.smul_def]⟩
end GlobalTheory

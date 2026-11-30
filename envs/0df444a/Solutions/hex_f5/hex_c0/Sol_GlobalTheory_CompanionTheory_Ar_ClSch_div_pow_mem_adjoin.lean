-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ClSch.div_pow_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:16:49.261853+00:00
-- url     : https://prove2.me/submissions/6196c38d-a8ba-473f-b03a-b69e5ac03d0f

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_d5.hex_54.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsProperIntegralModel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ClSch
open Polynomial HomogeneousLocalization
variable {Ω : Type} [Field Ω] {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
namespace GlobalTheory.CompanionTheory.Ar.ClSch
theorem _root_.solution {c : κ} (hc : x c ≠ 0) (n : ℕ) {v : Ω} (hv : v ∈ coordSpan o x ^ n) :
    v / x c ^ n ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
  have hV : ∀ w ∈ coordSpan o x, w / x c ∈ Algebra.adjoin o (Set.range fun j => x j / x c) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      exact Algebra.subset_adjoin ⟨j, rfl⟩
    | zero => simp
    | add a b _ _ ha hb =>
      rw [add_div]
      exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def, mul_div_assoc]
      exact mul_mem (Subalgebra.algebraMap_mem _ r) ha
  induction n generalizing v with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hv
    obtain ⟨r, rfl⟩ := hv
    simpa using Subalgebra.algebraMap_mem _ r
  | succ n ih =>
    rw [pow_succ] at hv
    induction hv using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      have : a * b / x c ^ (n + 1) = (a / x c ^ n) * (b / x c) := by
        rw [pow_succ]
        field_simp
      rw [this]
      exact mul_mem (ih ha) (hV b hb)
    | add a _ b _ ha hb =>
      rw [add_div]
      exact add_mem ha hb
end GlobalTheory.CompanionTheory.Ar.ClSch

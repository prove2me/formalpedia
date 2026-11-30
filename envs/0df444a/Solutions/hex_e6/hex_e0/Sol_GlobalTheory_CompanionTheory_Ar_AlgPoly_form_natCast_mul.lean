-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.AlgPoly.form_natCast_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T09:43:57.975025+00:00
-- url     : https://prove2.me/submissions/8e819a0f-e8b4-4aae-af50-32cbb9d41c0f

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
import Theorems.hex_be.hex_8a.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_zero
import Theorems.hex_a4.hex_ab.Thm_GlobalTheory_CompanionTheory_Ar_AlgPoly_form_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.AlgPoly
theorem _root_.solution {f : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (n : ℕ) :
    IsMultiHomog (f * (n : MRing ι)) a := by
  induction n with
  | zero => simpa using form_zero a
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact form_add ih hf
end GlobalTheory.CompanionTheory.Ar.AlgPoly

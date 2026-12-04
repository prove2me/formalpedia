-- Prove2me | solution 1 for GlobalTheory.MemLoc.InvCris.periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:48:09.681893+00:00
-- url     : https://prove2.me/submissions/0cb818e5-af7a-4f09-8138-54cf44320dff

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_3b.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusCommStatement
import Definitions.hex_83.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRFiltrationLawsStatement
import Definitions.hex_86.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BcrisFrobeniusFixedFilZeroEqQpStatement
import Definitions.hex_11.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRGaloisInvariantsEqFinExtStatement
import Definitions.hex_f2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLawsStatement
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GaloisInvariantsBcrisEqMaxUnramified
import Theorems.hex_3d.hex_e8.Thm_GlobalTheory_MemLoc_InvCris_aeval_step
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc Polynomial
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.InvCris
variable {k Ω B D : Type} [Field k] [Field Ω] [Algebra k Ω] [CommRing B] [CommRing D]
  {U : IntermediateField k Ω} {ι : B →+* D} {O : Ω →+* D} {u : U →+* B} {φ : B →+* B} {σ : U →ₐ[k] U}
namespace GlobalTheory.MemLoc.InvCris
theorem _root_.solution [Nontrivial D] [Algebra.IsAlgebraic k Ω] (hι : Function.Injective ι)
    (hu : ∀ c : U, ι (u c) = O c) (hφ : ∀ c : U, φ (u c) = u (σ c)) (S : AddSubgroup B)
    (hS : ∀ b ∈ S, φ b ∈ S) (hO : ∀ b ∈ S, ∃ y, ι b = O y) {b : B} (hb : b ∈ S) :
    ∃ N, 0 < N ∧ φ^[N] b = b := by
  have hint : ∀ y : Ω, IsIntegral k y := fun y => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hit : ∀ (i : ℕ) (x : B), x ∈ S → φ^[i] x ∈ S := by
    intro i x hx
    induction i with
    | zero => exact hx
    | succ i ih => rw [Function.iterate_succ_apply']; exact hS _ ih
  have hinj0 : ∀ x ∈ S, φ x = 0 → x = 0 := by
    intro x hx h
    obtain ⟨y, hy⟩ := hO x hx
    have := aeval_step hι hu hφ hy (y' := 0) (by rw [h, map_zero, map_zero]) _ (minpoly.aeval k y)
    rw [← coeff_zero_eq_aeval_zero', map_eq_zero, minpoly.coeff_zero_eq_zero (hint y)] at this
    exact hι (by rw [hy, this, map_zero, map_zero])
  have hinj : ∀ (i : ℕ) (x : B), x ∈ S → φ^[i] x = φ^[i] b → x = b := by
    intro i
    induction i with
    | zero => exact fun x _ h => h
    | succ i ih =>
      intro x hx h
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
      refine ih x hx (sub_eq_zero.1 (hinj0 _ (S.sub_mem (hit i x hx) (hit i b hb)) ?_))
      rw [map_sub, h, sub_self]
  choose y hy using fun i : ℕ => hO _ (hit i b hb)
  have hroot : ∀ i, aeval (y i) (minpoly k (y 0)) = 0 := by
    intro i
    induction i with
    | zero => exact minpoly.aeval k _
    | succ i ih =>
      exact aeval_step hι hu hφ (hy i) (by rw [← hy (i + 1), Function.iterate_succ_apply']) _ ih
  obtain ⟨i, j, hij, h⟩ := (Polynomial.rootSet_finite (minpoly k (y 0)) Ω).exists_lt_map_eq_of_forall_mem
    (f := y) (fun i => (Polynomial.mem_rootSet_of_ne (minpoly.ne_zero (hint _))).2 (hroot i))
  refine ⟨j - i, Nat.sub_pos_of_lt hij, hinj i _ (hit _ _ hb) ?_⟩
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hij.le]
  exact hι (by rw [hy, hy, h])
end GlobalTheory.MemLoc.InvCris

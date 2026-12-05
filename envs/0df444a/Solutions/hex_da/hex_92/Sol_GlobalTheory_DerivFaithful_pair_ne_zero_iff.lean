-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.pair_ne_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:00.330864+00:00
-- url     : https://prove2.me/submissions/52d89a87-c6b8-41f3-9d1e-6d167f3f14bd

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_e4.hex_ec.Thm_GlobalTheory_DerivFaithful_pair_cons

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.SmoothForms GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CentralOps
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
open GlobalTheory
open GlobalTheory.DerivFaithful
variable {U A ι : Type} [Ring U] [Algebra ℂ U] [CommRing A] [Algebra ℂ A]
variable [DecidableEq ι] (e : ι → U)
    (hcomm : ∀ a b, e a * e b - e b * e a ∈ Submodule.span ℂ (Set.range e))
    (π : U →ₐ[ℂ] Module.End ℂ A)
    (hder : ∀ k (x y : A), π (e k) (x * y) = π (e k) x * y + x * π (e k) y)
    (χ : A →ₐ[ℂ] ℂ) (a : ι → A) (ha : ∀ k, χ (a k) = 0)
    (hδ : ∀ i k, χ (π (e i) (a k)) = if i = k then 1 else 0)
include hcomm hder ha hδ
theorem solution : ∀ (w : List ι) (β : Multiset ι), w.length = Multiset.card β →
    (χ (π (wordProd e w) (testProd a β)) ≠ 0 ↔ (w : Multiset ι) = β) := by
  intro w
  induction w with
  | nil =>
    intro β hβ
    have : β = 0 := Multiset.card_eq_zero.mp hβ.symm
    subst this
    simp [wordProd, testProd]
  | cons k w ih =>
    intro β hβ
    rw [pair_cons e hcomm π hder χ a ha hδ k w β (by simpa using hβ)]
    by_cases hk : k ∈ β
    · have hcard : w.length = Multiset.card (β.erase k) := by
        rw [Multiset.card_erase_of_mem hk, Nat.pred_eq_sub_one]; simp at hβ; omega
      rw [mul_ne_zero_iff, ih _ hcard]
      have hcnt : (β.count k : ℂ) ≠ 0 := by exact_mod_cast (Multiset.count_ne_zero.mpr hk)
      simp only [hcnt, ne_eq, not_false_eq_true, true_and]
      rw [← Multiset.cons_coe]
      constructor
      · intro h; rw [h, Multiset.cons_erase hk]
      · intro h; rw [← h]; simp
    · have hcnt : β.count k = 0 := Multiset.count_eq_zero.mpr hk
      simp only [hcnt, Nat.cast_zero, zero_mul, ne_eq, not_true_eq_false, false_iff]
      intro h; apply hk; rw [← h]; simp

-- Prove2me | solution 1 for GlobalTheory.DerivFaithful.pair_cons
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:50:03.494713+00:00
-- url     : https://prove2.me/submissions/de4bb62b-1ead-414e-abe6-33213d5eb3d7

import Definitions.hex_e1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPlaceRep
import Definitions.hex_8a.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FaithfulOfDerivationsDualFamily
import Theorems.hex_ad.hex_39.Thm_GlobalTheory_DerivFaithful_der_testProd
import Theorems.hex_9c.hex_e4.Thm_GlobalTheory_DerivFaithful_filt_vanish
import Theorems.hex_e3.hex_63.Thm_GlobalTheory_DerivFaithful_perm_sub_mem
import Theorems.hex_a2.hex_8c.Thm_GlobalTheory_DerivFaithful_testProd_mem_pow
import Theorems.hex_23.hex_61.Thm_GlobalTheory_DerivFaithful_wordProd_append
import Theorems.hex_9d.hex_b6.Thm_GlobalTheory_DerivFaithful_wordProd_mem_filt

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
theorem solution (k : ι) (w : List ι) (β : Multiset ι) (hlen : w.length + 1 = Multiset.card β) :
    χ (π (wordProd e (k :: w)) (testProd a β)) =
      (β.count k : ℂ) * χ (π (wordProd e w) (testProd a (β.erase k))) := by
  have hx : testProd a β ∈ (RingHom.ker χ) ^ (w.length + 1) := hlen ▸ testProd_mem_pow χ a ha β
  have hp : (k :: w).Perm (w ++ [k]) := (List.perm_append_singleton k w).symm
  have h1 := filt_vanish e π hder χ w.length _ (perm_sub_mem e hcomm hp w.length (by simp)) _ hx
  have e1 : wordProd e (k :: w) =
      (wordProd e (k :: w) - wordProd e (w ++ [k])) + wordProd e (w ++ [k]) := by abel
  rw [e1, map_add, LinearMap.add_apply, map_add, h1, zero_add, wordProd_append, map_mul,
    Module.End.mul_apply]
  have hD := der_testProd (π (e k)) (hder k) χ a ha k (fun j => hδ k j) β
  rw [← hlen] at hD
  have e2 : π (wordProd e [k]) (testProd a β) =
      (π (e k) (testProd a β) - algebraMap ℂ A (β.count k) * testProd a (β.erase k)) +
        algebraMap ℂ A (β.count k) * testProd a (β.erase k) := by simp [wordProd]
  rw [e2, map_add, map_add, filt_vanish e π hder χ w.length _ (wordProd_mem_filt e w) _ hD, zero_add,
    ← Algebra.smul_def, map_smul, map_smul, smul_eq_mul]

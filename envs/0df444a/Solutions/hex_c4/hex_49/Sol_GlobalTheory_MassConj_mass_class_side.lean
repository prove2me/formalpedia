-- Prove2me | solution 1 for GlobalTheory.MassConj.mass_class_side
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:30:14.984275+00:00
-- url     : https://prove2.me/submissions/4be653d8-76e9-4b11-82ec-8967c28ccd4c

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Definitions.hex_46.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumFiberwiseOfFiniteSupportComplex
import Definitions.hex_c2.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOverConjPairsEqOrbitSum
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumStabilizerWeightedPairOrbitsConjClassStatement
import Definitions.hex_f2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MassFormulaConjugationAction
import Theorems.hex_3c.hex_7c.Thm_GlobalTheory_MassConj_finite_support_weighted
import Theorems.hex_52.hex_2d.Thm_GlobalTheory_T_finsum_stabilizer_weighted_pair_orbits_conjClass
import Theorems.hex_f7.hex_88.Thm_GlobalTheory_finsum_fiberwise_of_finite_support


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.MassConj
namespace GlobalTheory.MassConj
theorem _root_.solution : ∀ (G : Type) [Group G] (X : Type) [MulAction G X] (Γ : Subgroup G) (Φ : Γ → X → ℂ),
    (∀ δ γ : Γ, ∀ x : X, Φ (δ * γ * δ⁻¹) ((δ : G) • x) = Φ γ x) →
    (∀ x : X, Finite (MulAction.stabilizer Γ x)) →
    {O : MulAction.orbitRel.Quotient Γ (GlobalTheory.MassConj.ConjPair Γ X) |
      Φ (Quotient.out O).elt (Quotient.out O).pt ≠ 0}.Finite →
    ∑ᶠ O : MulAction.orbitRel.Quotient Γ (GlobalTheory.MassConj.ConjPair Γ X),
        (1 / (Nat.card (MulAction.stabilizer Γ (Quotient.out O)) : ℂ)) *
          Φ (Quotient.out O).elt (Quotient.out O).pt =
      ∑ᶠ c : ConjClasses Γ, ∑ᶠ b : MulAction.orbitRel.Quotient
          (Γ ⊓ Subgroup.centralizer {((Quotient.out c : Γ) : G)} : Subgroup G) X,
        (1 / (Nat.card (MulAction.stabilizer (Γ ⊓ Subgroup.centralizer {((Quotient.out c : Γ) : G)} : Subgroup G)
          (Quotient.out b)) : ℂ)) * Φ (Quotient.out c) (Quotient.out b) := by
  intro G _ X _ Γ Φ hinv hstab hfin
  rw [GlobalTheory.finsum_fiberwise_of_finite_support
    (fun O : MulAction.orbitRel.Quotient Γ (ConjPair Γ X) => ConjClasses.mk (Quotient.out O).elt) _
    (finite_support_weighted Φ hfin)]
  refine finsum_congr fun c => ?_
  have h := GlobalTheory.T.finsum_stabilizer_weighted_pair_orbits_conjClass G X Γ Φ hinv (Quotient.out c)
  have e : ConjClasses.mk (Quotient.out c) = c := Quotient.out_eq c
  rw [e] at h
  exact h
end GlobalTheory.MassConj

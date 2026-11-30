-- Prove2me | solution 1 for GlobalTheory.GoodCharsCompare.eq_of_rootsBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:51:34.082163+00:00
-- url     : https://prove2.me/submissions/93c64460-f794-411a-8c5d-86838409b56d

import Mathlib
import Definitions.hex_5f.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspValueComparison
import Definitions.hex_d0.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameCharacterTorusValues
import Definitions.hex_21.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusOrbitDegreeOverPrimeFieldFbar
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodCharsCompare
open Polynomial Formalism.CyclotomicNorms GlobalTheory.IndefiniteRowSideFullHecke.CuspValueComparison GlobalTheory.IndefiniteRowSideFullHecke.TameCharacterTorusValues
variable {g : ℕ} [Fact g.Prime]
open Polynomial
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.GoodCharsCompare
namespace _root_.GlobalTheory.GoodCharsCompare
theorem _root_.solution {f h : (ZMod g)[X]} (hf : f.Monic) (hh : h.Monic)
    (e : _root_.Formalism.CyclotomicNorms.rootsBar f = _root_.Formalism.CyclotomicNorms.rootsBar h) : f = h := by
  have key : ∀ {p : (ZMod g)[X]}, p.Monic →
      ((_root_.Formalism.CyclotomicNorms.rootsBar p).map fun a => X - C a).prod = p.map (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g)) := by
    intro p hp
    unfold _root_.Formalism.CyclotomicNorms.rootsBar
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hp.map _)
      IsAlgClosed.card_roots_eq_natDegree
  apply Polynomial.map_injective (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g))
    (algebraMap (ZMod g) (_root_.Formalism.CyclotomicNorms.Fbar g)).injective
  rw [← key hf, ← key hh, e]
end _root_.GlobalTheory.GoodCharsCompare
end GlobalTheory.GoodCharsCompare

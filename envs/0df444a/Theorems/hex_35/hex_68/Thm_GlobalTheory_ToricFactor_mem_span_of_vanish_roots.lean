-- Prove2me | Theorems.hex_35.hex_68.Thm_GlobalTheory_ToricFactor_mem_span_of_vanish_roots
-- name    : GlobalTheory.ToricFactor.mem_span_of_vanish_roots
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T22:55:00.833791+00:00
-- url     : https://prove2.me/theorems/3568bc10-673d-5680-8ed3-9c9dd60eabee
-- title:
--   Toric Factor: mem span of vanish roots
-- statement:
--   The Toric Factor construction uses the mem span of vanish roots property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L68-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PropEOfAdmissible.lean#L68-L104

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_dc.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ToNatAddValMul
import Definitions.hex_40.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PropEOfAdmissible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys
open scoped TensorProduct
open GlobalTheory GlobalTheory.ToricFactor
open MvPolynomial

theorem GlobalTheory.ToricFactor.mem_span_of_vanish_roots {O O' : Type} [CommRing O] [CommRing O'] [IsDomain O'] [Algebra O O']
    (hf : Function.Injective (algebraMap O O')) {n : ℕ} (hn : 0 < n) {ζ : O'} (hζ : IsPrimitiveRoot ζ n) {R : ℕ}
    (h : MvPolynomial (Fin R ⊕ Fin R) O)
    (hev : ∀ u : Fin R ⊕ Fin R → O'ˣ, (∀ q, u q ^ n = 1) → (∀ a, u (.inr a) = 1) →
      aeval (fun q => ((u q : O'ˣ) : O') - 1) h = 0) :
    h ∈ Ideal.span (Set.range (fun i : Fin R => (X (Sum.inr i) : MvPolynomial (Fin R ⊕ Fin R) O)) ∪
      Set.range (fun i : Fin R => (1 + X (Sum.inl i)) ^ n - 1)) := by sorry

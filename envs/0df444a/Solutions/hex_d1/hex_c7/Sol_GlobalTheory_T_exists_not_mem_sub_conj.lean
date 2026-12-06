-- Prove2me | solution 1 for GlobalTheory.T.exists_not_mem_sub_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:36.523672+00:00
-- url     : https://prove2.me/submissions/652b0b20-f161-4970-ad0e-7664b3a848f8

import Mathlib
import Definitions.hex_27.hex_27.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConj
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_83.hex_16.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsNotMemSubConjStatement
import Theorems.hex_93.hex_3e.Thm_GlobalTheory_CompanionTheory_CommAlg_conj_not_trivial_mod_maximal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (bar : 𝓞 E ≃+* 𝓞 E), (∀ a : 𝓞 E, ((bar a : 𝓞 E) : E) = IsCMField.complexConj E (a : E)) → Algebra.Unramified (𝓞 (maximalRealSubfield E)) (𝓞 E) → ∀ m : Ideal (𝓞 E), m.IsMaximal → ∃ a : 𝓞 E, a - bar a ∉ m := by
  first | exact @GlobalTheory.CompanionTheory.CommAlg.conj_not_trivial_mod_maximal | exact GlobalTheory.CompanionTheory.CommAlg.conj_not_trivial_mod_maximal | (intros; apply GlobalTheory.CompanionTheory.CommAlg.conj_not_trivial_mod_maximal <;> assumption)
end _root_.GlobalTheory.T

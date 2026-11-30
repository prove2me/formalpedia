-- Prove2me | solution 1 for GlobalTheory.T.ray_primes_principal_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:01:24.32885+00:00
-- url     : https://prove2.me/submissions/c6f97fae-c068-443a-8741-479951c9855d

import Mathlib
import Definitions.hex_e9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimesPrincipalGenerator
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_4a.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RayPrimesPrincipalGeneratorStatement
import Theorems.hex_fe.hex_be.Thm_GlobalTheory_Mem_An_exists_generator_of_mem_rayPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (𝔮 : Ideal (𝓞 K)), 𝔮 ≠ ⊥ → ∀ (X : ℝ), ∀ v ∈ rayPrimes 𝔮 X, ∃ π : 𝓞 K, v.asIdeal = Ideal.span {π} ∧ π - 1 ∈ 𝔮 := by
  first | exact @GlobalTheory.Mem.An.exists_generator_of_mem_rayPrimes | exact GlobalTheory.Mem.An.exists_generator_of_mem_rayPrimes | (intros; apply GlobalTheory.Mem.An.exists_generator_of_mem_rayPrimes <;> assumption)
end _root_.GlobalTheory.T

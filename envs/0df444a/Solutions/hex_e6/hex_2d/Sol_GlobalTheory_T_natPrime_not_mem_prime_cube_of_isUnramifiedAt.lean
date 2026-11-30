-- Prove2me | solution 1 for GlobalTheory.T.natPrime_not_mem_prime_cube_of_isUnramifiedAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:31:02.680534+00:00
-- url     : https://prove2.me/submissions/c0223119-deaf-4c9e-a09e-c29552e19aa3

import Mathlib
import Definitions.hex_bc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatPrimeNotMemPrimeCubeOfIsUnramifiedAt
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_88.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatPrimeNotMemPrimeCubeOfIsUnramifiedAtStatement
import Theorems.hex_26.hex_30.Thm_GlobalTheory_natPrime_not_mem_cube_of_isUnramifiedAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WeierstrassCurve GlobalTheory GlobalTheory.Published GlobalTheory.CMModel Formalism.L2.Th1.F
open scoped IntermediateField BigOperators Topology
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (K H : Type) [Field K] [NumberField K] [Field H] [NumberField H] [Algebra K H] (x : K) (P : Ideal (𝓞 H)) [P.IsPrime], p.Prime → Module.finrank ℚ K = 2 → x ^ 2 = -(p : K) → P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 K) P → (p : 𝓞 H) ∉ P ^ 3 := by
  first | exact @GlobalTheory.natPrime_not_mem_cube_of_isUnramifiedAt | exact GlobalTheory.natPrime_not_mem_cube_of_isUnramifiedAt | (intros; apply GlobalTheory.natPrime_not_mem_cube_of_isUnramifiedAt <;> assumption)
end _root_.GlobalTheory.T

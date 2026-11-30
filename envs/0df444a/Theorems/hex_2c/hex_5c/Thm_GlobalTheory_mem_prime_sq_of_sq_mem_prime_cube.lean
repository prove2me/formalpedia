-- Prove2me | Theorems.hex_2c.hex_5c.Thm_GlobalTheory_mem_prime_sq_of_sq_mem_prime_cube
-- name    : GlobalTheory.mem_prime_sq_of_sq_mem_prime_cube
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:37:31.179831+00:00
-- url     : https://prove2.me/theorems/2c5c558e-a1fb-52b4-a769-2a0fd5ff12eb
-- title:
--   Global Theory: mem prime sq of sq mem prime cube
-- statement:
--   The Global Theory construction uses the mem prime sq of sq mem prime cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatPrimeNotMemPrimeCubeOfIsUnramifiedAt.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatPrimeNotMemPrimeCubeOfIsUnramifiedAt.lean#L12-L27

import Mathlib
import Definitions.hex_6b.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumOfIsIntegersLattice
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_81.hex_28.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsDiscreteValuationRingValuationSubringAtPrime
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_f1.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrimeSpanOfSqEqNegPrimeStatement
import Definitions.hex_bc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatPrimeNotMemPrimeCubeOfIsUnramifiedAt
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
open GlobalTheory

theorem GlobalTheory.mem_prime_sq_of_sq_mem_prime_cube {A : Type} [CommRing A] [IsDedekindDomain A]
    (P : Ideal A) [hP : P.IsPrime] (hP0 : P ≠ ⊥) (Y : A) (h : Y ^ 2 ∈ P ^ 3) : Y ∈ P ^ 2 := by sorry

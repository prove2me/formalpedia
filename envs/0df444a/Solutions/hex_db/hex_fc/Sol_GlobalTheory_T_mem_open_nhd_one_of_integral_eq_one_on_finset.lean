-- Prove2me | solution 1 for GlobalTheory.T.mem_open_nhd_one_of_integral_eq_one_on_finset
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:44:37.06509+00:00
-- url     : https://prove2.me/submissions/dadce8ad-f16d-48e8-896d-7a4c13426957

import Mathlib
import Definitions.hex_32.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpenNhdOneOfIntegralEqOneOnFinset
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_07.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOpenNhdOneOfIntegralEqOneOnFinsetStatement
import Theorems.hex_8a.hex_90.Thm_GlobalTheory_FixLevOpen_mem_of_isOpen_of_eq_one_on_finset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (U : Set (finU E n)), IsOpen U →
    (1 : finU E n) ∈ U → ∃ T : Finset (Pl E), ∀ u : finU E n, (∀ v ∈ T, cLoc v (u : UA E n) = 1) →
    (∀ (v : Pl E) (i j : Fin n), (cLoc v (u : UA E n)) i j ∈ v.adicCompletionIntegers E) →
    (∀ (v : Pl E) (i j : Fin n), (cLoc v (u : UA E n))⁻¹ i j ∈ v.adicCompletionIntegers E) → u ∈ U := by
  first | exact @GlobalTheory.FixLevOpen.mem_of_isOpen_of_eq_one_on_finset | exact GlobalTheory.FixLevOpen.mem_of_isOpen_of_eq_one_on_finset | (intros; apply GlobalTheory.FixLevOpen.mem_of_isOpen_of_eq_one_on_finset <;> assumption)

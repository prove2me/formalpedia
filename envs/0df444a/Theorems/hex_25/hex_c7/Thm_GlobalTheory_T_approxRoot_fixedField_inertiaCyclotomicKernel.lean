-- Prove2me | Theorems.hex_25.hex_c7.Thm_GlobalTheory_T_approxRoot_fixedField_inertiaCyclotomicKernel
-- name    : GlobalTheory.T.approxRoot_fixedField_inertiaCyclotomicKernel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T17:54:51.123802+00:00
-- url     : https://prove2.me/theorems/25c76b58-a7e2-5267-940c-4ebce0f73f82
-- title:
--   T: approx Root fixed Field inertia Cyclotomic Kernel
-- statement:
--   The T construction uses the approx Root fixed Field inertia Cyclotomic Kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxRootFixedFieldInertiaCyclotomicKernelStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApproxRootFixedFieldInertiaCyclotomicKernelStatement.lean#L8-L9

import Mathlib
import Definitions.hex_81.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxRootFixedFieldInertiaCyclotomicKernel
import Mathlib
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemCycAlgOfPow
import Definitions.hex_76.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApproxRootFixedFieldInertiaCyclotomicKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ GlobalTheory.RecOne GlobalTheory.AlmostEt
open scoped Matrix NNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.approxRoot_fixedField_inertiaCyclotomicKernel : ∀ (l : ℕ) [Fact l.Prime], l ≠ 2 → ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (A : ValuationSubring Ω), OverL l A → ∀ v : Valuation Ω ℝ≥0, (∀ x : Ω, v x ≤ 1 ↔ x ∈ A) → 0 < v (l : Ω) → v (l : Ω) < 1 → ApproxRoot l v (Fix Ω (ineCyc l A)) := by sorry

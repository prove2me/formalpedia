-- Prove2me | Theorems.hex_1a.hex_b9.Thm_UpperTheory_Reformulated_B_Ra2_finite_of_alg
-- name    : UpperTheory.Reformulated.B.Ra2.finite_of_alg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:54.340166+00:00
-- url     : https://prove2.me/theorems/1ab9a4da-44ce-493e-9065-7268ff84b1fa
-- title:
--   Ra2: finite of alg
-- statement:
--   The Ra2 construction uses the finite of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteOfApprox.lean#L192-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteOfApprox.lean#L192-L208

import Mathlib
import Definitions.hex_37.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_ResMapBijective
import Definitions.hex_fb.hex_f2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteOfApprox
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open UpperTheory.Reformulated.B.Ra2

theorem UpperTheory.Reformulated.B.Ra2.finite_of_alg :
    ∀ {O R : Type} [inst : CommRing O] [inst_1 : IsDomain O] [inst_2 : IsDiscreteValuationRing O]
      [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [inst_4 : CommRing R] [IsDomain R] [inst_6 : Algebra O R]
      [UpperTheory.V.Alg.IsCO O R],
      Function.Injective (⇑(Algebra.algebraMap O R) : O → R) →
        (∀ (a : R), ∃ (P : Polynomial O), P ≠ (0 : Polynomial O) ∧ (Polynomial.aeval a : Polynomial O → R) P = (0 : R)) →
          Module.Finite O R := by sorry

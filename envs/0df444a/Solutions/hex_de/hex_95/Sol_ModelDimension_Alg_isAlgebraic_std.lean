-- Prove2me | solution 1 for ModelDimension.Alg.isAlgebraic_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:02.301052+00:00
-- url     : https://prove2.me/submissions/df752f1a-f24c-4954-92ce-db96384c90e7

import Mathlib
import Definitions.hex_a5.hex_15.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_EventuallyRoot
import Definitions.hex_fd.hex_fc.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_IsAlgebraicStd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Filter Topology
open ModelDimension ModelDimension.Alg
namespace ModelDimension.Alg
theorem _root_.solution {A B : Type} [CommRing A] [IsDomain A] [CommRing B] [IsDomain B] [Algebra A B]
    (P : StandardEtalePresentation A B) (g : B) : IsAlgebraic A g := by
  haveI : Algebra.IsStandardEtale A B := ⟨⟨P⟩⟩
  have hx : IsIntegral A P.x := ⟨P.f, P.monic_f, P.hasMap.1⟩
  have hp : ∀ p : A[X], IsAlgebraic A (aeval P.x p) := fun p =>
    (IsIntegral.of_mem_of_fg _ hx.fg_adjoin_singleton _ (aeval_mem_adjoin_singleton _ _)).isAlgebraic
  obtain ⟨p, n, h⟩ := P.exists_mul_aeval_x_g_pow_eq_aeval_x g
  have hu : aeval P.x P.g ^ n ≠ 0 := (P.hasMap.2.pow n).ne_zero
  refine IsAlgebraic.of_mul (y := aeval P.x P.g ^ n) (mem_nonZeroDivisors_of_ne_zero hu) ((hp _).pow n) ?_
  rw [mul_comm, h]
  exact hp p
end ModelDimension.Alg

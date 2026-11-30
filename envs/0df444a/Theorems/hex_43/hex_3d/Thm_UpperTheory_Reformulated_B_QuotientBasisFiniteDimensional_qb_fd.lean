-- Prove2me | Theorems.hex_43.hex_3d.Thm_UpperTheory_Reformulated_B_QuotientBasisFiniteDimensional_qb_fd
-- name    : UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional.qb_fd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:25:59.505715+00:00
-- url     : https://prove2.me/theorems/433d3858-a940-46e1-8eab-aa1c21fa840b
-- title:
--   Quotient Basis Finite Dimensional: qb fd
-- statement:
--   The Quotient Basis Finite Dimensional construction uses the qb fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/QuotientBasisFiniteDimensional.lean#L3-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/QuotientBasisFiniteDimensional.lean#L3-L12

import Mathlib
import Definitions.hex_84.hex_bd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_QuotientBasisFiniteDimensional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.QuotientBasisFiniteDimensional.qb_fd :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {ι : Type} [Finite ι]
    (f : ι → PadicAlgCl l),
    ∃ (K : IntermediateField ℚ_[l] (PadicAlgCl l)), FiniteDimensional ℚ_[l] ↥K ∧ ∀ (i : ι), f i ∈ K := by sorry

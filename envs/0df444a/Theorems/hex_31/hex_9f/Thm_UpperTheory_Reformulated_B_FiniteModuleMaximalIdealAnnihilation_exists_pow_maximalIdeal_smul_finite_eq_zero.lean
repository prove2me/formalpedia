-- Prove2me | Theorems.hex_31.hex_9f.Thm_UpperTheory_Reformulated_B_FiniteModuleMaximalIdealAnnihilation_exists_pow_maximalIdeal_smul_finite_eq_zero
-- name    : UpperTheory.Reformulated.B.FiniteModuleMaximalIdealAnnihilation.exists_pow_maximalIdeal_smul_finite_eq_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:31.84527+00:00
-- url     : https://prove2.me/theorems/319f305e-b837-42a3-a667-4eb75b71a8c6
-- title:
--   Finite Module Maximal Ideal Annihilation: exists pow maximal Ideal smul finite eq zero
-- statement:
--   The Finite Module Maximal Ideal Annihilation construction uses the exists pow maximal Ideal smul finite eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteModuleMaximalIdealAnnihilation.lean#L3-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteModuleMaximalIdealAnnihilation.lean#L3-L30

import Mathlib
import Definitions.hex_ca.hex_8c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteModuleMaximalIdealAnnihilation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FiniteModuleMaximalIdealAnnihilation.exists_pow_maximalIdeal_smul_finite_eq_zero :
    ∀ (R Q : Type) [inst : CommRing R] [inst_1 : IsLocalRing R]
    [inst_2 : AddCommGroup Q] [inst_3 : _root_.Module R Q] [Finite Q],
    ∃ (c : ℕ), ∀ a ∈ IsLocalRing.maximalIdeal R ^ c, ∀ (z : Q), a • z = (0 : Q) := by sorry

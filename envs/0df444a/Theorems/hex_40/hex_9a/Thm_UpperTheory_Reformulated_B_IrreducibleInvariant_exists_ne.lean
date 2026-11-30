-- Prove2me | Theorems.hex_40.hex_9a.Thm_UpperTheory_Reformulated_B_IrreducibleInvariant_exists_ne
-- name    : UpperTheory.Reformulated.B.IrreducibleInvariant.exists_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:21.677351+00:00
-- url     : https://prove2.me/theorems/409a7994-e329-492c-811f-ef5c121eb314
-- title:
--   Irreducible Invariant: exists ne
-- statement:
--   The Irreducible Invariant construction uses the exists ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleInvariant.lean#L19-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrreducibleInvariant.lean#L19-L66

import Mathlib
import Definitions.hex_f3.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrreducibleInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.IrreducibleInvariant.exists_ne :
    ∀ {Γ k : Type} [inst : Group Γ] [inst_1 : Field k] (ρ : Γ →* GL (Fin (2 : ℕ)) k),
      UpperTheory.Reformulated.B.IrreducibleInvariant.IsIrr ρ →
        ∀ (g : GL (Fin (2 : ℕ)) k),
          ∃ (s : Γ),
            (↑(g * (ρ : Γ → GL (Fin (2 : ℕ)) k) s * g⁻¹) : Matrix (Fin (2 : ℕ)) (Fin (2 : ℕ)) k) (0 : Fin (2 : ℕ))
                (1 : Fin (2 : ℕ)) ≠
              (0 : k) := by sorry

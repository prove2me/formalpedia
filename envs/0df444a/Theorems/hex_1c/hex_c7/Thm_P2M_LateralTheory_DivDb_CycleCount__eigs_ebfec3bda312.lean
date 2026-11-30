-- Prove2me | Theorems.hex_1c.hex_c7.Thm_P2M_LateralTheory_DivDb_CycleCount__eigs_ebfec3bda312
-- name    : P2M_LateralTheory_DivDb_CycleCount__eigs_ebfec3bda312
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:21.367693+00:00
-- url     : https://prove2.me/theorems/1cc7c3c1-7260-5af7-b576-78637c09961c
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  eigs ebfec3bda312: P2 M Lateral Theory Div Db Cycle Count  eigs ebfec3bda312
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  eigs ebfec3bda312 construction uses the P2 M Lateral Theory Div Db Cycle Count  eigs ebfec3bda312 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L131-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L131-L173

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_8c.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PowEig
import Definitions.hex_ed.hex_b1.Def_Development_EtaleCohomology_DivisorCycles_CycleCount2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.CycleCount₂
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem P2M_LateralTheory_DivDb_CycleCount__eigs_ebfec3bda312 [IsAlgClosed C] [CharZero C] {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hS : Sys p) (hy : IsUnit y) (hπ : ∀ j, y * p j = p (π j) * y) (hD : Disj y π p) :
    ∃ f : Fin n → C, Function.Injective f ∧ ∀ i, ∃ w : Fin N → C, w ≠ 0 ∧
      y *ᵥ w = f i • w ∧ ∀ k, ¬ π.SameCycle i k → p k *ᵥ w = 0 := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«eigs» := P2M_LateralTheory_DivDb_CycleCount__eigs_ebfec3bda312

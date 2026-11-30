-- Prove2me | Theorems.hex_44.hex_0f.Thm_P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e
-- name    : P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:50:28.647594+00:00
-- url     : https://prove2.me/theorems/440f7f3d-54ba-51d6-93af-3eaaf18509fe
-- title:
--   P2 M Lateral Theory Div Db Cycle Count  fixed scalar d8eb13c5693e: P2 M Lateral Theory Div Db Cycle Count  fixed scalar d8eb13c5693e
-- statement:
--   The P2 M Lateral Theory Div Db Cycle Count  fixed scalar d8eb13c5693e construction uses the P2 M Lateral Theory Div Db Cycle Count  fixed scalar d8eb13c5693e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L175-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/CycleCount2.lean#L175-L259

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

theorem P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e [IsAlgClosed C] {n : ℕ} (p : Fin n → Mat C N) (y : Mat C N) (π : Equiv.Perm (Fin n))
    (hS : Sys p) (hπ : ∀ j, y * p j = p (π j) * y) (hdeg : Deg n y) (hD : Disj y π p)
    (f : Fin n → C) (hf : Function.Injective f) (hfe : ∀ i, ∃ w : Fin N → C, w ≠ 0 ∧
      y *ᵥ w = f i • w ∧ ∀ k, ¬ π.SameCycle i k → p k *ᵥ w = 0) (i : Fin n) (hi : π i = i) :
    ∃ c : C, y * p i = c • p i := by sorry

alias «LateralTheory».«DivDb».«CycleCount₂».«fixed_scalar» := P2M_LateralTheory_DivDb_CycleCount__fixed_scalar_d8eb13c5693e

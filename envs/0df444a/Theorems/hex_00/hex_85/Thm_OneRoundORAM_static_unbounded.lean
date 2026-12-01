-- Prove2me | Theorems.hex_00.hex_85.Thm_OneRoundORAM_static_unbounded
-- name    : OneRoundORAM.static_unbounded
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:26:05.647939+00:00
-- url     : https://prove2.me/theorems/0085ea32-6867-522e-bac1-c1b7bb675d48
-- title:
--   Static ORAM on unbounded sequences: $p + r \ge N_1$
-- statement:
--   Take a $k$-round balls-in-bins ORAM scheme that is static (reads never change physical memory), has $r$ registers, worst-case overhead $p$, and $|B_1| \ge N_1$. Suppose every list of operations has correctness advantage $0$ and every obliviousness adversary has advantage $0$. Then $$N_1 \;\le\; p + r.$$

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM

namespace OneRoundORAM

theorem static_unbounded {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    (k N₁ N₂ m r w₂ p : ℕ)
    (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hst : O.IsStatic) (hB : N₁ ≤ Fintype.card B₁)
    (hp : O.WorstCaseOverhead p)
    (hcor : ∀ ops : List (Op N₁ B₁), O.corAdv ops = 0)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, O.oblAdv A = 0) :
    N₁ ≤ p + r := by sorry

end OneRoundORAM

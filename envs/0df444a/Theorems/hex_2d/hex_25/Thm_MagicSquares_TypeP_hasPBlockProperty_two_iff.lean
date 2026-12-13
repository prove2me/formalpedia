-- Prove2me | Theorems.hex_2d.hex_25.Thm_MagicSquares_TypeP_hasPBlockProperty_two_iff
-- name    : MagicSquares.TypeP.hasPBlockProperty_two_iff
-- status  : Proved
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:38:40.365207+00:00
-- url     : https://prove2.me/theorems/2d25c3df-f122-53b2-aa5f-ca6636370236
-- title:
--   At $p=2$, the block condition has classical form
-- statement:
--   For a square $M$ of order $n>0$, the property `HasPBlockProperty 2 M` holds exactly when every cyclic $2\times2$ block has sum $2(n^2-1)$. This is the source's recovery of the classical block condition from its type-$p$ generalization. The proof obligation is an exact equivalence, not just one direction.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), §1, pp. 1--2, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_fa.hex_2a.Def_LorchTypeP

namespace MagicSquares
namespace TypeP

variable {n p : ℕ}

theorem hasPBlockProperty_two_iff [NeZero n] (M : Square n ℕ) :
    HasPBlockProperty (n := n) 2 M ↔
      ∀ i j : ℕ, M (cyc i) (cyc j) + M (cyc i) (cyc (j + 1)) + M (cyc (i + 1)) (cyc j) +
        M (cyc (i + 1)) (cyc (j + 1)) = 2 * (n ^ 2 - 1) := by sorry

end TypeP
end MagicSquares

-- Prove2me | Theorems.hex_20.hex_62.Thm_MagicSquares_TypeP_lorch_thm_4_4
-- name    : MagicSquares.TypeP.lorch_thm_4_4
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:42:04.243474+00:00
-- url     : https://prove2.me/theorems/2062484b-260e-51bd-8ab1-09fb06bca9ff
-- title:
--   Theorem 4.4 — the linear construction of type-$p$ most-perfect squares
-- statement:
--   For every prime $p$ and every $r\ge2$, the square of order $p^r$ produced from Lorch's matrix is a linear type-$p$ most-perfect square: it contains every value from $0$ to $p^{2r}-1$ once, is pandiagonal magic, and has both the complementary and the $p\times p$ block properties. All source hypotheses are retained, including prime modulus and $r\ge2$.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Theorem 4.4, p. 10, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem lorch_thm_4_4 (hr : 2 ≤ r) :
    IsTypePMostPerfect p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares

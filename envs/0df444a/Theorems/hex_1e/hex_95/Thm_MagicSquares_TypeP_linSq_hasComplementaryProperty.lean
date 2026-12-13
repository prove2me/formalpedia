-- Prove2me | Theorems.hex_1e.hex_95.Thm_MagicSquares_TypeP_linSq_hasComplementaryProperty
-- name    : MagicSquares.TypeP.linSq_hasComplementaryProperty
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:41:15.848602+00:00
-- url     : https://prove2.me/theorems/1e952a64-7c02-55c6-94c9-ed2513a2490c
-- title:
--   Lemma 4.2 — the constructed square is complementary
-- statement:
--   For every prime $p$ and every $r\ge2$, the array produced by `LorchM` has the complementary property: starting at any location, the $p$ symbols at mutual distance $p^{r-1}$ along a broken main diagonal sum to $p(p^{2r}-1)/2$. In the doubled integer formulation, twice that orbit sum equals $p(p^{2r}-1)$.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.2, p. 8, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem linSq_hasComplementaryProperty (hr : 2 ≤ r) :
    HasComplementaryProperty p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares

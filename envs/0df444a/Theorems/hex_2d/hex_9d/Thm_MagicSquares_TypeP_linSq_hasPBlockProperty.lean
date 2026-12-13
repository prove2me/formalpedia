-- Prove2me | Theorems.hex_2d.hex_9d.Thm_MagicSquares_TypeP_linSq_hasPBlockProperty
-- name    : MagicSquares.TypeP.linSq_hasPBlockProperty
-- status  : Open
-- author  : @Yuxuan Xu
-- created : 2026-12-13T13:41:28.718944+00:00
-- url     : https://prove2.me/theorems/2d9db67e-bb28-58ef-b942-d9da292ffd32
-- title:
--   Lemma 4.3 — the constructed square has the block property
-- statement:
--   For every prime $p$ and every $r\ge2$, every cyclic $p\times p$ block of the constructed natural square has sum $p^2(p^{2r}-1)/2$. Twice the sum therefore equals $p^2(p^{2r}-1)$. The statement covers wrapped blocks, not just the aligned partition of the array.
-- source:
--   John Lorch, *Linear Type-p Most-Perfect Squares*, arXiv:1712.09600v1 (2017), Lemma 4.3, pp. 8--9, https://arxiv.org/abs/1712.09600v1

import Definitions.hex_5a.hex_1b.Def_LorchLinear

namespace MagicSquares
namespace TypeP

variable {p r : ℕ} [Fact p.Prime]

theorem linSq_hasPBlockProperty (hr : 2 ≤ r) :
    HasPBlockProperty p (linSq r (LorchM (p := p) r)) := by sorry

end TypeP
end MagicSquares

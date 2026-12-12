-- Prove2me | Theorems.hex_1a.hex_1c.Thm_MindUpload_InterleaveSlack_exactAlternatingClockMargin
-- name    : MindUpload.InterleaveSlack.exactAlternatingClockMargin
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T16:35:42.660175+00:00
-- url     : https://prove2.me/theorems/1a1c3d0f-fde9-534e-b4a8-42b5fd2c66f5
-- title:
--   Maximum common gap in an alternating two-clock replay with bounded offset
-- statement:
--   In a synthetic distributed replay audit, clock A records three events at integer times $a_1,a_2,a_3$ and clock B records two events at integer times $b_1,b_2$. The order to audit is A1, B1, A2, B2, A3, with a common minimum adjacent gap $h\ge0$. An unknown constant integer offset $d\in[L,U]$ is added to both times on clock B, where $L\le U$. Put $f=\max(a_1-b_1,a_2-b_2)$ and $g=\min(a_2-b_1,a_3-b_2)$.
--
--   Prove that the order with all four gaps at least $h$ is realizable if and only if
--   $$h\le\min\left(U-f,\ g-L,\ \left\lfloor\frac{g-f}{2}\right\rfloor\right).$$
--   In particular, a negative bound means that even the weak ordering does not fit. The problem assumes the identity of each event is known and uses a single additive clock correction, not drift or lost event pairing. It audits compatibility of the hypothesized replay order, not whether that order necessarily occurred.
-- source:
--   https://mind-upload.com/projects/distributed/

import Mathlib.Tactic.Ring

namespace MindUpload.InterleaveSlack

theorem exactAlternatingClockMargin (a₁ a₂ a₃ b₁ b₂ L U h : ℤ) (hLU : L ≤ U) :
    let f := max (a₁-b₁) (a₂-b₂)
    let g := min (a₂-b₁) (a₃-b₂)
    (∃ d : ℤ, L ≤ d ∧ d ≤ U ∧
      a₁+h ≤ b₁+d ∧ b₁+d+h ≤ a₂ ∧
      a₂+h ≤ b₂+d ∧ b₂+d+h ≤ a₃) ↔
    h ≤ min (min (U-f) (g-L)) ((g-f)/2) := by sorry

end MindUpload.InterleaveSlack

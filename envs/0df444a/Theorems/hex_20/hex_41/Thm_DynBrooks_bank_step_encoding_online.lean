-- Prove2me | Theorems.hex_20.hex_41.Thm_DynBrooks_bank_step_encoding_online
-- name    : DynBrooks.bank_step_encoding_online
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-09T14:26:33.791155+00:00
-- url     : https://prove2.me/theorems/2041c62d-2972-5de2-a71d-824feb2881a9
-- title:
--   Local sparse-bank instruction simulation implies bounded online operation simulation
-- statement:
--   Consider a finite sparse-bank RAM program and a fixed ordinary word-RAM program equipped with a local instruction simulation certificate at word width $w$ and constants $C,E$. Every completed physical operation has the same output as the corresponding banked operation, including when address or time budgets have not been assumed. Suppose every reachable state through the current batch meets the address-capacity condition, and the current operation has $\lceil\log_2(z+2)\rceil\le h$ for every occupied population $z$. If its first banked completion takes at most $T$ instructions and uses at most $S$ occupied bank entries, then the ordinary RAM meets the bounds $$T_{\rm physical}\le C(h+1)^2(1+T),\qquad S_{\rm physical}\le C(1+S).$$ The space bound applies to each intermediate physical configuration, including those between two consecutive bank instructions.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Original lifting argument for composed instruction blocks and the blocking sequential input model.

import Definitions.hex_ac.hex_8a.Def_DynBrooks_BankStepEncoding

namespace DynBrooks

theorem bank_step_encoding_online (L : BankProgram) (P : Program) (E : ℕ) (C : ℝ) (w : ℕ)
    (hC : 0 ≤ C) (machine : BankStepEncoding L P E C w) :
    ∀ (ω : ℕ → BitVec w) (inp : List ℕ) (ops : List (List ℕ)) (j : ℕ),
      (∀ out, DynApproxIdx.Main.opOutput P ω inp ops j = some out →
        bankOutput L ω inp ops j = some out) ∧
      ∀ (T S : ℝ) (h : ℕ), BankTrace L ω inp ops j (fun _ z => bankFits E w z) →
        BankTrace L ω inp ops j (fun i z => i = j → Nat.clog 2 (z+2) ≤ h) →
        BankWithin L ω inp ops j T S →
        DynApproxIdx.Main.WithinBounds P ω inp ops j
          (C*((h:ℝ)+1)^2*(1+T)) (C*(1+S)) := by sorry

end DynBrooks

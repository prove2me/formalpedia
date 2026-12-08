-- Prove2me | Theorems.hex_2e.hex_30.Thm_RobustQAC0_corollary_14
-- name    : RobustQAC0.corollary_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:25:35.526683+00:00
-- url     : https://prove2.me/theorems/2e305cb1-fdd9-5287-bf02-0676951453d3
-- title:
--   Corollary 14 — $\mathrm{EQAC0}\not\subseteq\mathrm{AC0}[p]$ for every prime $p$, and $\mathrm{EQAC0}\not\subseteq\mathrm{ACC0}$ if $\mathrm{ACC0}\subsetneq\mathrm{TC0}$
-- statement:
--   (a) For every prime $p$ there is a language in EQAC0 that is not in AC0[$p$].
--
--   (b) If $\mathrm{ACC0}\subsetneq\mathrm{TC0}$ (every ACC0 language is in TC0 and some TC0 language is not in ACC0), then there is a language in EQAC0 that is not in ACC0.
--
--   Differences from the source:
--   - reading: "under the assumption that $\mathrm{ACC0}\subset\mathrm{TC0}$" → proper inclusion: $\mathrm{ACC0}\subseteq\mathrm{TC0}$ and $\mathrm{ACC0}\ne\mathrm{TC0}$; reason: p. 6 states $\mathrm{ACC0}\subseteq\mathrm{TC0}$ as known and calls strictness open; the proof uses $\mathrm{ACC0}\ne\mathrm{TC0}$
--   - reading: $\mathrm{MOD}_m$ gates of AC0[$m$] (not defined in the paper) → $\mathrm{MOD}_m(y)=1$ iff $\sum y_i\not\equiv0\pmod m$; reason: the usual convention; $\mathrm{MOD}_m$ and its negation give the same class
-- source:
--   Grier, Morris, Wu, The Robustness of QAC0, arXiv:2610.02154v1, Corollary 14, p. 19

import Mathlib
import Definitions.hex_26.hex_c1.Def_RobustQAC0_BoolCircuit
import Definitions.hex_82.hex_45.Def_RobustQAC0_Classes

namespace RobustQAC0

/-- **Corollary 14**, arXiv:2610.02154v1, p. 19. (a) For all primes `p`, `EQAC0 ⊄ AC0[p]`: some
language in EQAC0 is not in AC0[p]. (b) If `ACC0 ⊊ TC0` (every ACC0 language is in TC0 and some
TC0 language is not in ACC0), then `EQAC0 ⊄ ACC0`. -/
theorem corollary_14 :
    (∀ p : ℕ, p.Prime → ∃ L : Language, InEQAC0 L ∧ ¬ InAC0Mod p L) ∧
    (((∀ L : Language, InACC0 L → InTC0 L) ∧ ∃ L : Language, InTC0 L ∧ ¬ InACC0 L) →
      ∃ L : Language, InEQAC0 L ∧ ¬ InACC0 L) := by sorry

end RobustQAC0

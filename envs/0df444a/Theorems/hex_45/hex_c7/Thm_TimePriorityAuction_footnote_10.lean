-- Prove2me | Theorems.hex_45.hex_c7.Thm_TimePriorityAuction_footnote_10
-- name    : TimePriorityAuction.footnote_10
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:14.702082+00:00
-- url     : https://prove2.me/theorems/45c70bcd-6a6b-598d-a8ca-dec07bd11420
-- title:
--   Footnote 10 — single winner: a unique equilibrium for every T ≥ 0; total effort falls and revenue rises in T on [0, ∞)
-- statement:
--   Footnote 10 (arXiv:2512.10094v3, p. 18). With one winner and $n_l=N-1\ge2$ losers, linear costs $Ck$ that contribute to platform revenue, and $V,C,\lambda>0$: for every $T\ge0$ a unique type-symmetric equilibrium $(k_l^*(T),k_w^*(T))$ of the continuation game exists (it is interior), and equilibrium total effort $k_w^*+(N-1)k_l^*$ strictly decreases and platform revenue $V-Nu_l^*$ strictly increases in $T$ on $[0,\infty)$.
--
--   Differences from the source:
--   - reading: 'decreases and … increases monotonically in T' → StrictAntiOn and StrictMonoOn on [0, ∞); reason: Appendix B.2 shows K'(T) = −H_T/H_K < 0 (PDF 55-56)
--   - reading: 'user costs are linear and contribute to platform revenue' → cost C·k with C > 0; platform revenue V − N·u*_l (mwLoserValue); reason: the paper's revenue formula 'sequencer revenue V − N u_l' (PDF 43) and Section 4's R*_A = V − N u*_l (p. 15)
--   - reading: 'a unique type-symmetric equilibrium exists' → unique among all (k_l, k_w) ∈ [0, ∞)², and it is interior (0 < k_l, 0 < k_w); reason: the paper's equilibria are interior (Proposition 3.2); a corner profile is not an equilibrium
--   - encoding: the single-winner payoffs of Section 3/4 → the multi-winner payoffs with n_w = 1; reason: they coincide at every profile with K > 0; Lean's x/0 = 0 at the all-zero profile, which is not an equilibrium
-- source:
--   arXiv:2512.10094v3, Footnote 10, p. 18

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Footnote 10** (arXiv:2512.10094v3, p. 18). In the single-winner case (`nw = 1`,
`nl = N − 1`, linear costs), a unique type-symmetric equilibrium `(k*_l(T), k*_w(T))` exists for
every `T ≥ 0` (it is interior), and on `[0, ∞)` equilibrium total effort
`k*_w + (N − 1) k*_l` is strictly decreasing and platform revenue `V − N u*_l` strictly
increasing in `T`. Atoms: (exists), (effort), (revenue). -/
theorem footnote_10 (nl : ℕ) (hnl : 2 ≤ nl) (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C)
    (hlam : 0 < lam) :
    ∃ kl kw : ℝ → ℝ,
      (∀ T : ℝ, 0 ≤ T →
        0 < kl T ∧ 0 < kw T ∧
        ∀ a b : ℝ, IsTSNE 1 nl V C lam T a b ↔ (a = kl T ∧ b = kw T)) ∧
      StrictAntiOn (fun T => kw T + (nl : ℝ) * kl T) (Set.Ici 0) ∧
      StrictMonoOn (fun T => V - ((1 + nl : ℕ) : ℝ) * mwLoserValue 1 nl V C lam T (kl T) (kw T))
        (Set.Ici 0) := by sorry

end TimePriorityAuction

-- Prove2me | Theorems.hex_44.hex_a8.Thm_Atlas500_GroupC_TCS6621_strong
-- name    : Atlas500.GroupC.TCS6621_strong
-- status  : Open
-- author  : @Brian Carpenter
-- created : 2026-12-15T04:13:32.225014+00:00
-- url     : https://prove2.me/theorems/44a8b9b3-2470-5da1-ada6-f19a0b03f6c9
-- title:
--   Glauber coloring mixing to arbitrary accuracy in polynomial time (strong form)
-- statement:
--   There are absolute constants $C,a\in\mathbb{N}$ such that for every
--   $n\ge1$, every graph $G$ on $n$ vertices, every $q$ with
--   $\deg_G(i)+2\le q$ for all vertices $i$, and every $k\in\mathbb{N}$, the
--   heat-bath coloring chain `colorStep G` satisfies
--   `mixed (colorStep G) (properColors G) t (1/(k+2))` for some
--   $t\le (C+1)n^{a+1}(k+1)$. Taking $k=2$ recovers the $1/4$ accuracy asked by
--   `Atlas500.GroupC.TCS6621` after absorbing the factor $3$ into the constant.
-- source:
--   TCS500 Atlas problem #20 (TCS-6621), formalized in Definitions.Def_TCS500_C_Circuits; quantitative strengthening of TCS500 #20: mixing to accuracy 1/(k+2) in time O(k n^{a+1}).

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

open scoped Classical

noncomputable section

namespace Atlas500.GroupC

theorem TCS6621_strong : ∃ C a : ℕ, ∀ n, 1 ≤ n → ∀ (G : Graph n) (q : ℕ),
    (∀ i, (G.neighborFinset i).card + 2 ≤ q) → ∀ k : ℕ,
    ∃ t ≤ (C+1)*n^(a+1)*(k+1),
      mixed (colorStep (q:=q) G) (properColors G) t ((1 : ℝ) / (k + 2)) := by
  sorry

end Atlas500.GroupC

end

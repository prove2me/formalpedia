-- Prove2me | Theorems.hex_44.hex_17.Thm_Makespan3_eight_job_lower
-- name    : Makespan3.eight_job_lower
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T23:09:22.112537+00:00
-- url     : https://prove2.me/theorems/441712ee-07a1-5898-b774-2cf05704c2f7
-- title:
--   Eight-job bound: short rates above $L_*$ lose at $A=v^2$
-- statement:
--   Let $v\in(0.445,0.446)$ be the root of $v^3-v^2-2v+1=0$ and $L_*=\frac{2+17v-8v^2}{41}$. For every short rate $L$ with
--   $$L_*<L\le v^2,$$
--   the history rule at long rate $A=v^2$ is forced to a ratio strictly above $1+v$: some $q>1+v$ satisfies $\mathrm{ForcedLower}(\mathrm{twoRate}\ \mathrm{history}\ v^2\ L,\ q)$.
--
--   The witness is the eight-job construction. Put $c=1-A$ and $D=2c^4+2c^3+c^2-1$, and let
--   $$b=\frac{c(2c-1)}{D},\quad B=1-b,\quad z=\Bigl(\frac1c-c\Bigr)b,\quad M=1-cb-c^2b,\quad h=\frac{1-z}{2}.$$
--   Release $z$ at time $0$; release $b$, $cb$ and $c^2b$ at $\varepsilon$; and release $B$, $M$, $h$, $h$ at $z+\varepsilon$. The offline queues $(b,B)$, $(cb,c^2b,M)$, $(z,h,h)$ finish by $1+\varepsilon$.
--
--   Online, the job $B$ triggers a short lock and $M$ a long lock. The limiting makespan is
--   $$H_8(A,L)=F(c)-(A-L)B, \qquad F(c)=\frac{-3+3c+c^2+3c^3+3c^4-2c^5}{D}.$$
--   This is strictly increasing in $L$ and equals $1+v$ at $L=L_*$. So the history rule at $A=v^2$ attains $1+v$ for no $L>L_*$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem eight_job_lower (v L : ℝ) (hv : RootV v) (hL1 : Lstar v < L) (hL2 : L ≤ v^2) :
    ∃ q, 1 + v < q ∧ ForcedLower (twoRate .history (v^2) L) q := by sorry

end Makespan3

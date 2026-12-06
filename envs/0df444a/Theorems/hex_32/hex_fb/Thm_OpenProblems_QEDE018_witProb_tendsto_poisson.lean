-- Prove2me | Theorems.hex_32.hex_fb.Thm_OpenProblems_QEDE018_witProb_tendsto_poisson
-- name    : OpenProblems.QEDE018.witProb_tendsto_poisson
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-12-05T18:07:42.908868+00:00
-- url     : https://prove2.me/theorems/32fb3661-cff7-55da-b31e-4ea9197a68e8
-- title:
--   Poisson limit for small periodic witnesses
-- statement:
--   Let $T=(T_1,\dots,T_n)$ be a tuple of Wang tiles over the colour set $[c]=\{0,\dots,c-1\}$; tile $T_i$ has north, east, south and west colours $N(T_i),E(T_i),S(T_i),W(T_i)$, and tiles may not be rotated. The tuple tiles $\mathbb Z^2$ if there is a placement $f:\mathbb Z^2\to[n]$ with $E(T_{f(x,y)})=W(T_{f(x+1,y)})$ and $N(T_{f(x,y)})=S(T_{f(x,y+1)})$ for all $x,y$. Write $P_c(n)$ for the probability that $n$ independent tiles, all of whose $4n$ edge colours are independent and uniform on $[c]$, tile $\mathbb Z^2$ (the definition `tileProb` of QED-E018).
--
--   An injective periodic witness of size $a\ge1$ for $T$ consists of an injective labelling $\varphi:[a]\to[n]$ and two commuting permutations $r,u$ of $[a]$ generating a transitive action, such that $$E(T_{\varphi(t)})=W(T_{\varphi(r t)}),\qquad N(T_{\varphi(t)})=S(T_{\varphi(u t)})\qquad(t\in[a]).$$ Write $Q_c(n,K)$ for the probability that $n$ uniformly random tiles have such a witness of some size $1\le a\le K$ (`witProb c n K`). For $a\ge1$ let $w(a)$ be the number of ordered pairs of commuting permutations of $[a]$ generating a transitive action, $\kappa(a)=w(a)/a!$, and $\mu_K(\lambda)=\sum_{a=1}^{K}\kappa(a)\lambda^a$.
--
--   For every real $\lambda>0$ and every $K\ge0$,
--   $$\lim_{c\to\infty}Q_c\bigl(\lfloor\lambda c^2\rfloor,K\bigr)=1-e^{-\mu_K(\lambda)}.$$
--
--   The number of injective periodic witnesses of size at most $K$ converges in distribution to a Poisson variable with mean $\mu_K(\lambda)$; this statement records the resulting limit of the probability that at least one exists. (One can show $w(a)=(a-1)!\,\sigma(a)$, so $\kappa(a)=\sigma(a)/a$, but the statement does not use this.)
-- source:
--   Intermediate result toward the QED-E018 open problem (Random Wang tiles), https://floration.github.io/QED/#QED-E018; mission https://prove2.me/missions/QED-E018%3A_Random_Wang_tiles

import Mathlib
import Definitions.hex_e1.hex_3e.Def_QED_E018
import Definitions.hex_59.hex_76.Def_QEDE018_witness

namespace OpenProblems.QEDE018
theorem witProb_tendsto_poisson (l : ℝ) (hl : 0 < l) (K : ℕ) :
    Filter.Tendsto (fun c : ℕ => witProb c ⌊l * (c : ℝ) ^ 2⌋₊ K) Filter.atTop
      (nhds (1 - Real.exp (-witnessMean l K))) := by sorry
end OpenProblems.QEDE018

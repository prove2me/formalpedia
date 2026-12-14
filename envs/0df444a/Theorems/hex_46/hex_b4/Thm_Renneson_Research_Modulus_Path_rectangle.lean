-- Prove2me | Theorems.hex_46.hex_b4.Thm_Renneson_Research_Modulus_Path_rectangle
-- name    : Renneson.Research.Modulus.Path.rectangle
-- status  : Proved
-- author  : @jarfo
-- created : 2026-12-14T18:22:01.315263+00:00
-- url     : https://prove2.me/theorems/46b454ba-9642-5a89-ae25-0555ee4f4bc5
-- title:
--   Finite price check for the four-label gap argument (780 gap types)
-- statement:
--   A *type* is a pair $t=(m,d)\in\mathbb{Z}^2$ (a gap $m$ and a gain $d$; `Step`). For integers $v,k$ let $\mathrm{pay}(v,k)$ (`Pay`) mean that $0\le k\le v$ and $\lfloor v/8\rfloor+\mathrm{wt}(v\bmod 8)\le k$, where $\mathrm{wt}$ counts binary ones; equivalently, $v$ is a sum of exactly $k$ coins from $\{1,2,4,8\}$. For types $a=(u,h)$ and $b=(m,d)$ put $T(a,b)=\mathrm{pay}(15+u+h-m-d,\ 4+h-d)$ (`Test`), and let $0=(0,0)$. A type $t=(m,d)$ is *feasible* (`Feasible`) if $m\ge 12$, $7d<m$, and neither $T(t,0)$ nor $T(0,t)$ holds. Its cost (`cost`) is $c(t)=m-16-2d$.
--
--   The primary types with their weights $w$ (`primary`, `weight`) are $(12,-1)\colon 2$, $R_0=(12,0)\colon 5$, $B_0=(13,-1)\colon 1$, $(14,0)\colon 2$, $(15,0)\colon 1$, $H_0=(15,1)\colon 4$; every other type has $w=0$. Let $\kappa(B_0)=1$, $\kappa(H_0)=8$ and $\kappa(a)=7$ otherwise (`largeCap`). With $[\cdot]$ the indicator, the allowance is $\alpha(t)=c(t)+w(t)-5\,[c(t)\ge 16]$ and the budget is $\beta(t,k)=\alpha(t)+[t\in\{(26,2),(29,3)\}\text{ and }d<k]$. Let $J(a,b,t)$ (`Joint`) mean $T(a,b)$, $T(b,a)$, $t\ne a+b$ and $T(t,a+b)$, with coordinatewise addition. Write $h_a$ for the gain of $a$ and $x^+=\max(x,0)$. For a flag $f$ (true for the distinguished first sibling) put
--
--   - $D_2(f;t,a,b)=\max\bigl(1+[J(a,b,t)\text{ or }(f\text{ and }a=b=R_0)],\ ([T(a,b)]-h_a)^+\bigr)$;
--   - $D_3(f;t,a,b,c)=\max\bigl(\pi,\ 1+[J(a,b,t)\text{ or }J(a,c,t)],\ ([T(a,b)]+[T(a,c)]-h_a)^+\bigr)$, where $\pi=3$ if $f$, $a=b=c=R_0$ and $J(a,b,t)$; $\pi=2$ if $f$ and $a=b=c=H_0$; $\pi=1$ otherwise;
--   - $\mathrm{bill}_2(t;a,b)=\frac{w(a)}{D_2(\mathrm{true};t,a,b)}+\frac{w(b)}{D_2(\mathrm{false};t,b,a)}$ and $\mathrm{bill}_3(t;a,b,c)=\frac{w(a)}{D_3(\mathrm{true};t,a,b,c)}+\frac{w(b)}{D_3(\mathrm{false};t,b,a,c)}+\frac{w(c)}{D_3(\mathrm{false};t,c,a,b)}$ (rational numbers).
--
--   A type $t$ *fits* (`Fits`) if $\alpha(t)\ge 0$ and for all primary $a,b,c$ (ordered, repetitions allowed) for which none of $T(a,t)$, $T(b,t)$, $T(c,t)$ holds: $w(a)\le\beta(t,1)$, $\kappa(a)\le\beta(t,4)$, $\mathrm{bill}_2(t;a,b)\le\beta(t,2)$ and $\mathrm{bill}_3(t;a,b,c)\le\beta(t,3)$.
--
--   **Theorem.** For all integers $12\le m\le 50$ and $-12\le d\le 7$, the type $t=(m,d)$ satisfies (`safety`)
--
--   $$t\ \text{feasible and}\ c(t)<20\ \Longrightarrow\ t\ \text{fits, and}\ \bigl(c(t)<16\ \Rightarrow\ T((26,2),t)\ \text{and}\ T((29,3),t)\bigr).$$
--
--   This is a computational certificate: the proof is an exhaustive finite check, carried out by the Lean kernel, of the decidable statement above for all $39\cdot 20=780$ pairs $(m,d)$.
--
--   Role: this is the small arithmetic certificate of Section 3.4. By (P2) a sender of type $a$ can reach the receiver $t$ only if $T(a,t)$ fails. The fractions bound the primary receipts from one, two or three siblings using (P3) and (P4), $\kappa$ covers four or more siblings, and $T((26,2),t)$, $T((29,3),t)$ exclude secondary receipts. `finite_prices` combines the check with two facts: every feasible type of cost below 20 lies in this rectangle, and every type of cost at least 20 fits. This gives (P5) for every receiver. Summing (P5) proves the extension $16g\in A$ of Lemma 3.1.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c; Lean declaration `Research.Modulus.Path.rectangle` at https://github.com/sidequestbob/fonollosa-minimum-modulus/blob/e6ccf3cfecc7f4f59521d5d495be477a24771944/lean/FormalReduction/PriceCheck.lean#L16-L19

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

namespace Research.Modulus.Path

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem rectangle : ∀ i : Fin 39, ∀ j : Fin 20,
    safety ((i.val : ℤ)+12,(j.val : ℤ)-12) := by sorry
end Research.Modulus.Path

end Renneson

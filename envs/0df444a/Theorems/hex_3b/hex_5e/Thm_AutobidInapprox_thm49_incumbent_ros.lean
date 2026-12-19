-- Prove2me | Theorems.hex_3b.hex_5e.Thm_AutobidInapprox_thm49_incumbent_ros
-- name    : AutobidInapprox.thm49_incumbent_ros
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:17:29.525556+00:00
-- url     : https://prove2.me/theorems/3b5e7271-281f-5c7a-9141-ab8abc7e3e1c
-- title:
--   Theorem 4.9 reduction: the incumbent RoS inequality $\mu t_1+\sum(1-x_C)\ge\sum(1-x_C)\frac{1+\epsilon}{M}m_C-\beta T$
-- statement:
--   This is the incumbent's RoS inequality from the proof of Theorem 4.9, proved on the full welfare reduction instance.
--
--   Consider the welfare reduction instance of Theorem 4.9 with $\eta>0$, $K>0$, $\epsilon>0$, $1+\epsilon<M$, $\mu\ge0$ and a nonempty label set. Let $(\boldsymbol m^{(\tau)},\boldsymbol x^{(\tau)})_{\tau=1}^T$ be an $(\alpha,\beta,\mu)$-approximate responsive learning sequence (Definition 4.7). Fix a clause $C$, and write
--
--   - $x_C^{(\tau)}$ for the fraction of the incumbent clause item won by the clause autobidder $C$ in round $\tau$;
--   - $m_C^{(\tau)}$ for $C$'s multiplier in round $\tau$.
--
--   Then for every $t_1\le T$,
--
--   $$
--   \mu\, t_1+\sum_{\tau=t_1+1}^{T}\bigl(1-x_C^{(\tau)}\bigr)\;\ge\;\sum_{\tau=t_1+1}^{T}\bigl(1-x_C^{(\tau)}\bigr)\,\frac{1+\epsilon}{M}\,m_C^{(\tau)}\;-\;\beta T .
--   $$
--
--   This is the display on p. 36 of the proof of Theorem 4.9. It comes from the incumbent clause autobidder's time-average RoS constraint. In every round the incumbent obtains exactly the fraction $1-x_C^{(\tau)}$ of the incumbent clause item, which it values at $1$, and it pays $C$'s bid $\frac{1+\epsilon}{M}m_C^{(\tau)}$ per unit. Item 2 of Definition 4.7, together with $m_{\mathrm{safe},C}=(1-\mu)M/(1+\epsilon)$, makes that bid at least $1-\mu$. So in each of the first $t_1$ rounds the incumbent's surplus is at most $\mu$.
--
--   Combined with the tail bound (if $m_C^{(\tau)}\ge M$ after $t_1$, then $\sum_{\tau>t_1}(1-x_C^{(\tau)})\le(\mu t_1+\beta T)/\epsilon$), this shows that a clause autobidder with a persistent surplus captures almost all of the incumbent clause item.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 36, the incumbent's RoS display), Definitions 4.1 and 4.7 (pp. 18-21), Table 5 (p. 16)

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The incumbent's RoS constraint in the Theorem 4.9 reduction** (arXiv:2602.09110v1, proof of
Theorem 4.9, p. 36: "The RoS constraint of the incumbent clause autobidder yields
`μ t₁ + Σ_{τ = t₁+1}^{T} (1 − x_C^{(τ)}) ≥ Σ_{τ = t₁+1}^{T} (1 − x_C^{(τ)}) ((1+ε)/M) m_C^{(τ)} − βT`.
Here we used the fact that in the first `t₁` rounds the incumbent clause autobidder pays at least
`1 − μ` for the incumbent clause item"). On the full reduction instance `wcspInstance` with
`η, K, ε > 0`, `1 + ε < M`, `μ ≥ 0` and a nonempty label set, every `(α, β, μ)`-approximate
responsive learning sequence satisfies this inequality for every clause and every `t₁ ≤ T`, where
`x_C^{(τ)}` is the fraction of the incumbent clause item won by the clause autobidder `C = (c, 0)`
and `m_C^{(τ)}` is its multiplier. -/
theorem thm49_incumbent_ros (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ : 0 ≤ μ) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x) (c : ι) (t₁ : ℕ)
    (ht₁ : t₁ ≤ T) :
    μ * t₁ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) ≥
      ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) *
        ((1 + ε) / M * m τ (Sum.inr (c, 0))) - β * T := by
  sorry

end AutobidInapprox

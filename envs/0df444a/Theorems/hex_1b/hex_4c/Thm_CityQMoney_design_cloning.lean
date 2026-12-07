-- Prove2me | Theorems.hex_1b.hex_4c.Thm_CityQMoney_design_cloning
-- name    : CityQMoney.design_cloning
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:29:51.486352+00:00
-- url     : https://prove2.me/theorems/1b4c637e-a00a-522b-9633-111e2544e2bf
-- title:
--   Optimal cloning bound: $t\to t+1$ cloning fidelity at most $(t+1)/(d+t)$
-- statement:
--   *(Werner 1998; Ji–Liu–Song 2018.)* Let $S$ be a valid ensemble on $\mathbb{C}^d$ that is a $(t+1)$-design, and let $\Phi$ be a valid channel from $t$ copies to $t+1$ copies. Then
--
--   $$
--   \sum_i p_i \,\bigl\langle \psi_i^{\otimes(t+1)} \bigm| \Phi\bigl(|\psi_i\rangle\langle\psi_i|^{\otimes t}\bigr) \bigm| \psi_i^{\otimes(t+1)} \bigr\rangle \le \frac{t+1}{d+t} .
--   $$
--
--   Finite designs of every order exist for all $d \ge 1$ (Seymour–Zaslavsky 1984), so the hypothesis is satisfiable.
-- source:
--   Werner, Optimal cloning of pure states, Phys. Rev. A 58 (1998), https://arxiv.org/abs/quant-ph/9804001; in the form of Ji–Liu–Song, CRYPTO 2018, https://eprint.iacr.org/2018/544

import Mathlib
import Definitions.hex_4a.hex_14.Def_CityPRS
import Definitions.hex_1b.hex_02.Def_CityQMoney

namespace CityQMoney

open scoped BigOperators Matrix ComplexOrder
open CityPRS

/-- **Optimal cloning bound** (Werner, Phys. Rev. A 58, 1998; in the form used by Ji–Liu–Song,
CRYPTO 2018, ePrint 2018/544). If the ensemble `S` of pure states on `ℂ^d` is a `(t+1)`-design,
then every channel `Φ` from `t` copies to `t + 1` registers has average cloning fidelity
`∑ᵢ pᵢ ⟨ψᵢ^{⊗(t+1)}|Φ(|ψᵢ⟩⟨ψᵢ|^{⊗t})|ψᵢ^{⊗(t+1)}⟩ ≤ (t+1)/(d+t)`.

The hypothesis is satisfiable for all `d ≥ 1` and `t`: finite exact designs of every order
exist (Seymour–Zaslavsky, 1984). The model defines the `n`-copy Haar moment as
`Π_sym / C(d+n−1, n)`, so `IsDesign` compares the moment of `S` with that operator. -/
theorem design_cloning {d t : ℕ} (S : Ensemble d) (hS : S.IsValid) (hdes : S.IsDesign (t + 1))
    (Φ : Channel (Fin t → Fin d) (Fin (t + 1) → Fin d)) (hΦ : Φ.IsValid) :
    cloneFid S Φ ≤ ((t : ℝ) + 1) / ((d : ℝ) + t) := by
  sorry

end CityQMoney

-- Prove2me | Theorems.hex_22.hex_b2.Thm_CoherentZThreshold_eq_116
-- name    : CoherentZThreshold.eq_116
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:29.383308+00:00
-- url     : https://prove2.me/theorems/22b26958-2ba2-5870-a4f5-50576425709a
-- title:
--   Eq. (116): zero-syndrome vectors ↔ compatible polymer sets, and $\Xi_{\alpha|\mu}$ is the polymer partition function
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. Then
--   1. for every finite set $\Gamma$ of pairwise compatible polymers, $\mathbf c=\sum_{\gamma\in\Gamma}\mathbf 1_\gamma$ is a zero-syndrome vector;
--   2. every zero-syndrome vector $\mathbf c$ equals $\sum_{\gamma\in\Gamma}\mathbf 1_\gamma$ for exactly one finite set $\Gamma$ of pairwise compatible polymers (the empty set for $\mathbf c=0$);
--   so the two assignments are mutually inverse; and
--   3. for all $\alpha,\mu,\mathbf x$: $\Xi_{\alpha|\mu}(\mathbf x)=\sum_{\Gamma\ \mathrm{compatible}}\prod_{\gamma\in\Gamma}w^{\alpha|\mu}_\gamma(\mathbf x)$ (116).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: "zero-syndrome vectors correspond one to one to the finite sets of pairwise compatible polymers" → clause 1 (the map lands in zero-syndrome vectors) and clause 2 (unique preimage); reason: together they state that $\Gamma\mapsto\sum_{\gamma\in\Gamma}\mathbf 1_\gamma$ is a bijection
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (116), p. 13

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (116)** (p. 13). The zero-syndrome vectors correspond one to one to the finite sets of
pairwise compatible polymers via `Γ ↦ Σ_{γ ∈ Γ} 1_γ` (the empty set ↦ `0`), and
`Ξ_{α|µ} = Σ_{Γ compatible} ∏_{γ ∈ Γ} w^{α|µ}_γ`. -/
theorem eq_116 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4) :
    (∀ Γ : Finset (Polymer C.HX),
      RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ →
        C.HX *ᵥ ∑ γ ∈ Γ, indicator γ.1 = 0) ∧
    (∀ c : F2Vec n, C.HX *ᵥ c = 0 →
      ∃! Γ : Finset (Polymer C.HX),
        RandKSATSample.Main.IsCompatibleFamily (Incompatible C.HX) Γ ∧ ∑ γ ∈ Γ, indicator γ.1 = c) ∧
    (∀ (α μ : F2Vec k) (x : F2Vec mX), Xi C θ α μ x = polymerPartition C θ α μ x) := by sorry

end CoherentZThreshold

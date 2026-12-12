-- Prove2me | Theorems.hex_18.hex_99.Thm_SmoothVDCP_lemma_4_5
-- name    : SmoothVDCP.lemma_4_5
-- status  : Proved
-- author  : @agupte
-- created : 2026-12-12T06:46:07.051642+00:00
-- url     : https://prove2.me/theorems/18997703-a5f8-53ef-bf5b-bc9dc290ddba
-- title:
--   Lemma 4.5 — state combination by measuring a coset of $\langle\mathbf u\rangle$
-- statement:
--   Let $p$ be a prime, $H$ a finite abelian group, $s\in H$, $f_1,\dots,f_\ell:\mathbb F_p\to\widehat H$, and $\mathbf u\in\mathbb F_p^\ell$ nonzero. The joint state of the $\ell$ $p$-ary Fourier samples has amplitudes
--   $$\Phi(\mathbf x)=p^{-\ell/2}\prod_{i=1}^{\ell}\chi_s\bigl(f_i(x_i)\bigr),\qquad \mathbf x\in\mathbb F_p^\ell .$$
--   For every $\mathbf z\in\mathbb F_p^\ell$:
--   1. the coset $\mathbf z+\langle\mathbf u\rangle$ has total probability $\sum_{\mathbf y\in\mathbf z+\langle\mathbf u\rangle}|\Phi(\mathbf y)|^2=p^{1-\ell}$, so measuring the coset gives a uniformly random coset;
--   2. on that coset, relabelling $\mathbf z+t\mathbf u\mapsto t$ gives the $p$-ary Fourier sample with label $g(t)=\sum_i\bigl(f_i(z_i+tu_i)-f_i(z_i)\bigr)$, up to a global phase:
--   $$\Phi(\mathbf z+t\mathbf u)=\sqrt{p^{1-\ell}}\;\gamma\;\frac{\chi_s(g(t))}{\sqrt p}\quad\text{for all }t,$$
--   for some $\gamma\in\mathbb C$ with $|\gamma|=1$.
--
--   This is the operation the algorithm uses to combine samples along a relation $\mathbf u$.
--
--   **Formalization Note** The Lean statement covers the measurement statistics and the post-measurement state for every representative $\mathbf z$. It does not formalize the running-time claim $\mathrm{poly}(\ell,p,\log|H|)$ of the procedure.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §4.2, Lemma 4.5 and its proof

import Mathlib
import Definitions.hex_91.hex_01.Def_SmoothVDCP_Algebra

namespace SmoothVDCP

open Classical in
/-- **Lemma 4.5 (state combination)**, arXiv:2611.18857v1, §4.2, state-level content. Let `H` be a
finite abelian group, `s ∈ H`, `f_1, …, f_ℓ : 𝔽_p → Ĥ` and `u ∈ 𝔽_p^ℓ` nonzero. In the joint
state `Φ(x) = p^{-ℓ/2} ∏_i χ_s(f_i(x_i))` of `ℓ` `p`-ary Fourier samples, every coset
`z + ⟨u⟩` has probability `p^{1-ℓ}`, and on that coset `Φ(z + t u)` is, up to a global phase,
`√(p^{1-ℓ})` times the amplitude of the `p`-ary Fourier sample with label
`g(t) = ∑_i (f_i(z_i + t u_i) - f_i(z_i))`. -/
theorem lemma_4_5 (p : ℕ) [Fact p.Prime] (H : Type*) [AddCommGroup H] [Fintype H]
    (ℓ : ℕ) (s : H) (f : Fin ℓ → ZMod p → AddChar H ℂ) (u : Fin ℓ → ZMod p) (hu : u ≠ 0)
    (z : Fin ℓ → ZMod p) :
    let Φ : (Fin ℓ → ZMod p) → ℂ := fun x => (1 / Real.sqrt p : ℂ) ^ ℓ * ∏ i, f i (x i) s
    (∑ y : Fin ℓ → ZMod p, if (∃ t : ZMod p, y = z + t • u) then ‖Φ y‖ ^ 2 else 0) =
        (p : ℝ) ^ (1 - (ℓ : ℤ)) ∧
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ ∀ t : ZMod p,
        Φ (z + t • u) = (Real.sqrt ((p : ℝ) ^ (1 - (ℓ : ℤ))) : ℂ) * γ *
          fourierAmp (combine f u z).1 s t := by sorry

end SmoothVDCP

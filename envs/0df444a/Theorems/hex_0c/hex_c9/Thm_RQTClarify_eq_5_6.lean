-- Prove2me | Theorems.hex_0c.hex_c9.Thm_RQTClarify_eq_5_6
-- name    : RQTClarify.eq_5_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:31.369235+00:00
-- url     : https://prove2.me/theorems/0cc9ea33-e6d4-5863-a3a9-308f422d03a3
-- title:
--   Eqs. (5)–(6) — the two-rebit family $\Omega_r=\tfrac14(I\otimes I+rJ\otimes J)$ is a real state with maximally mixed marginals, operationally independent, and non-product for $r\ne0$
-- statement:
--   Let $J=\begin{pmatrix}0&-1\\1&0\end{pmatrix}$ and, for $r\in\mathbb R$ with $|r|\le1$, $\Omega_r=\tfrac14(I\otimes I+rJ\otimes J)$ on $\mathbb R^2\otimes\mathbb R^2$ (Eq. (5)). Then:
--
--   1. $J\otimes J$ is real symmetric with $(J\otimes J)^2=I$, so its eigenvalues are $\pm1$;
--   2. $\Omega_r$ is a real density operator (positive semidefinite, trace one);
--   3. both marginals of $\Omega_r$ (partial traces over the other rebit) equal $I/2$;
--   4. $\operatorname{tr}(EJ)=0$ for every real symmetric $2\times2$ matrix $E$, in particular for every local rebit effect;
--   5. for all real symmetric $2\times2$ matrices $E,F$,
--   $$
--   \operatorname{tr}[\Omega_r(E\otimes F)]=\tfrac14\operatorname{tr}(E)\operatorname{tr}(F)=\operatorname{tr}\big[\tfrac I2E\big]\operatorname{tr}\big[\tfrac I2F\big]\qquad\text{(Eq. (6))};
--   $$
--   6. $\Omega_r$ is operationally independent (Eq. (4)): for all real local POVMs $\{E_{a|x}\}_a$, $\{F_{b|y}\}_b$ (any settings, finitely many outcomes) there are conditional distributions with $\operatorname{tr}[\Omega_r(E_{a|x}\otimes F_{b|y})]=p(a|x)\,p(b|y)$;
--   7. if $r\ne0$, $\Omega_r$ is not the product of its marginals, and it is not a product $\rho\otimes\sigma$ of any real states.
--
--   Thus $\Omega_r$ is non-product but operationally independent.
--
--   Differences from the source:
--   - generalization: tr(EJ) = 0 and Eq. (6) for every local rebit effect E, F (real symmetric 0 ⪯ E ⪯ I) → for every real symmetric 2 × 2 matrix E, F; reason: every rebit effect is real symmetric; the paper's own argument uses only symmetry
--   - reading: 'J ⊗ J is real and symmetric and has eigenvalues ±1' → (J ⊗ J)ᵀ = J ⊗ J ∧ (J ⊗ J)(J ⊗ J) = 1; reason: a real symmetric involution has spectrum in {±1}; this is the property the paper uses for positivity
--   - reading: operationally independent: p(a,b|x,y) = tr[Ω_r(E_{a|x} ⊗ F_{b|y})] = p(a|x)p(b|y) (Eq. (4)) → RealQT.IsOpIndep id (Omega r): there exist conditional distributions q(a|x), q(b|y) (nonnegative, summing to 1) with the product form, for all real POVM families with any setting types and finite outcome types; reason: Eq. (4) read with (9b)'s ∃p(r), ∃p(q); the measurements are those of RQT (p. 5)
--   - encoding: ℝ² ⊗ ℝ², E ⊗ F, marginals → matrices indexed by Fin 2 → Fin 2, RealQT.piKron, RQTClarify.marginal (partial trace over the other rebit); reason: Kronecker product written entrywise on the joint index; same operators
--   - encoding: valid real density operator; product state ρ ⊗ σ → RealQT.IsDensity (PosSemidef, which over ℝ includes symmetry, and trace 1); RealQT.IsProductState id; reason: Definition I over ℝ and Eq. (3)
-- source:
--   Hoffreumon and Woods, Clarifications on the Experimental Status of Real Quantum Theory, arXiv:2610.03644v1, Eqs. (5)–(6), p. 5

import Mathlib
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep
import Definitions.hex_9b.hex_22.Def_RQTClarify_marginal
import Definitions.hex_10.hex_30.Def_RQTClarify_Omega

namespace RQTClarify

open Matrix

/-- **Eqs. (5)–(6)** (Sec. 2.1, p. 5). For every real `r` with `|r| ≤ 1`, with
`J = [[0, −1], [1, 0]]` and `Ω_r = ¼ (I ⊗ I + r J ⊗ J)` on two rebits:
(a) `J ⊗ J` is symmetric and squares to the identity (eigenvalues `±1`);
(b) `Ω_r` is a real density matrix (positive semidefinite, trace one);
(c) both marginals of `Ω_r` are maximally mixed, `I/2`;
(d) `tr(E J) = 0` for every real symmetric `2 × 2` matrix `E` (in particular every rebit effect);
(e) for all real symmetric `E, F`: `tr[Ω_r (E ⊗ F)] = ¼ tr E tr F = tr[(I/2) E] tr[(I/2) F]` (6);
(f) `Ω_r` is operationally independent w.r.t. real local POVMs (Eq. (4));
(g) for `r ≠ 0`, `Ω_r` is not the product of its marginals, and not a product of two real states. -/
theorem eq_5_6 (r : ℝ) (hr : |r| ≤ 1) :
    (JJᵀ = JJ ∧ JJ * JJ = 1) ∧
    RealQT.IsDensity (Omega r) ∧
    (marginal 0 (Omega r) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      marginal 1 (Omega r) = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∀ E : Matrix (Fin 2) (Fin 2) ℝ, Eᵀ = E → (E * J).trace = 0) ∧
    (∀ E F : Matrix (Fin 2) (Fin 2) ℝ, Eᵀ = E → Fᵀ = F →
      (Omega r * RealQT.piKron ![E, F]).trace = (1 / 4 : ℝ) * E.trace * F.trace ∧
      (1 / 4 : ℝ) * E.trace * F.trace =
        (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * E).trace *
          (((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * F).trace) ∧
    RealQT.IsOpIndep (κ := fun _ : Fin 2 => Fin 2) (id : Fin 2 → Fin 2) (Omega r) ∧
    (r ≠ 0 →
      Omega r ≠ RealQT.piKron (fun i : Fin 2 => marginal i (Omega r)) ∧
      ¬ RealQT.IsProductState (κ := fun _ : Fin 2 => Fin 2) (id : Fin 2 → Fin 2) (Omega r)) := by sorry

end RQTClarify

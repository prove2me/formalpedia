-- Prove2me | Theorems.hex_2c.hex_89.Thm_CoherentZThreshold_eq_72_75
-- name    : CoherentZThreshold.eq_72_75
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:45.612474+00:00
-- url     : https://prove2.me/theorems/2c8930d4-eed7-504e-b84a-6062458b607c
-- title:
--   Eqs. (72)–(75): Kraus operators of $\Lambda^f$ — completeness, action on $|\bar p\rangle_X$, product form, trace
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For every decision rule $f:\mathbb F_2^{m_X}\to\mathbb F_2^k$ and every admissible choice of recovery vectors $\mathbf e(\mathbf s)$ ($\mathbf e(\mathbf s)H_X^\top=\mathbf s$, $\mathbf e(\mathbf s)O_X^\top=f(\mathbf s)$), the operators $K_{\mathbf s}=Z(\mathbf e(\mathbf s))\Pi_{\mathbf s}U_\theta\Pi_{\mathcal Q}$ on the $n$-qubit space satisfy
--   1. $\sum_{\mathbf s}K_{\mathbf s}^\dagger K_{\mathbf s}=\Pi_{\mathcal Q}$ (72);
--   2. $K_{\mathbf s}|\bar{\mathbf p}\rangle_X=\sum_{\mathbf u}A_{\mathbf s,\mathbf u}|\overline{\mathbf p+\mathbf u+f(\mathbf s)}\rangle_X=\sum_{\mathbf u}A_{\mathbf s,\mathbf u}\bar Z(f(\mathbf s)+\mathbf u)|\bar{\mathbf p}\rangle_X$ for every $\mathbf p$ (73);
--   3. $K_{\mathbf s}=\big(\sum_{\mathbf u}A_{\mathbf s,\mathbf u}\bar Z(f(\mathbf s)+\mathbf u)\big)\Pi_{\mathcal Q}$ (74);
--   4. $\mathrm{Tr}\,K_{\mathbf s}=2^kA_{\mathbf s,f(\mathbf s)}$ (75).
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $\mathrm{Tr}\,K_{\mathbf s}=\sum_{\mathbf p}{}_X\langle\bar{\mathbf p}|K_{\mathbf s}|\bar{\mathbf p}\rangle_X$ → `Matrix.trace` of $K_{\mathbf s}$ on the full $n$-qubit space; reason: $K_{\mathbf s}=K_{\mathbf s}\Pi_{\mathcal Q}$, so both traces agree
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eqs. (72)–(75), p. 8

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eqs. (72)–(75)** (p. 8). For every decision rule `f` and every admissible choice `e` of
recovery vectors, the Kraus operators `K_s = Z(e(s)) Π_s U_θ Π_Q` satisfy
(72) `Σ_s K_s† K_s = Π_Q`;
(73) `K_s |p̄⟩_X = Σ_u A_{s,u} |p + u + f(s)⟩_X = Σ_u A_{s,u} Z̄(f(s) + u) |p̄⟩_X`;
(74) `K_s = (Σ_u A_{s,u} Z̄(f(s) + u)) Π_Q`;
(75) `Tr K_s = 2^k A_{s,f(s)}`. -/
theorem eq_72_75 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (f : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (he : IsRecoveryFor C f e) :
    (∑ s : F2Vec mX, (krausOp C θ e s)ᴴ * krausOp C θ e s = projQ C) ∧
    (∀ s p, krausOp C θ e s *ᵥ ketSX C 0 p = ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) ∧
      ∑ u : F2Vec k, amp C θ s u • ketSX C 0 (p + u + f s) =
        (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) *ᵥ ketSX C 0 p) ∧
    (∀ s, krausOp C θ e s = (∑ u : F2Vec k, amp C θ s u • Zbar C (f s + u)) * projQ C) ∧
    (∀ s, (krausOp C θ e s).trace = (2 : ℂ) ^ k * amp C θ s (f s)) := by sorry

end CoherentZThreshold

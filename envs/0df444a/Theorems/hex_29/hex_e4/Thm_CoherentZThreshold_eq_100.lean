-- Prove2me | Theorems.hex_29.hex_e4.Thm_CoherentZThreshold_eq_100
-- name    : CoherentZThreshold.eq_100
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:23:34.672721+00:00
-- url     : https://prove2.me/theorems/29e49a8a-ca01-56c5-9d49-5bc66bf653f8
-- title:
--   Eq. (100): $1-F_e^{\mathrm{ML}}\le\binom{2^k}{2}\max_{\alpha,\mu}\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A$
-- statement:
--   Fix a CSS code and angles $\theta\in(-\pi/4,\pi/4)^n$. For every maximum-likelihood decoder (with any admissible recovery), with $q=2^k$,
--   $$1-F_e^{\mathrm{ML}}\le\binom q2\max_{\alpha,\mu\in\mathbb F_2^k}\|g_{\alpha,\alpha+\mu}-g_{\mathrm{ave}|\mu}\|_A.$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - encoding: $\max_{\mathbf u}$ / $\max_{\alpha,\mu}$ over a finite set → `⨆` over the finite nonempty type; reason: the real supremum of a finite nonempty family is its maximum
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (100), p. 11

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (100)** (p. 11). For every maximum-likelihood decoder (with any admissible recovery),
`1 − F_e^ML ≤ binom(q, 2) max_{α,µ} ‖g_{α,α+µ} − g_ave|µ‖_A` with `q = 2^k`. -/
theorem eq_100 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k) (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) :
    1 - entFidelity (logicalChannel C θ e) ≤
      ((2 ^ k).choose 2 : ℝ) * ⨆ p : F2Vec k × F2Vec k, fourierOneNorm (gConv C θ p.1 (p.1 + p.2) - gAve C θ p.2) := by sorry

end CoherentZThreshold

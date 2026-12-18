-- Prove2me | Theorems.hex_17.hex_0d.Thm_CoherentZThreshold_eq_68
-- name    : CoherentZThreshold.eq_68
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:52.506236+00:00
-- url     : https://prove2.me/theorems/170d6ea7-80aa-5428-91d9-cbdcd70191f6
-- title:
--   Eq. (68): $1-F_e^{\mathrm{ML}}\le(2^k-1)^2ne^{-bd_Z}$ for a single code, without $k\le k_0$
-- statement:
--   Let a CSS $(r,c)$-QLDPC code have $k\ge1$, $r\ge2$, $c\ge1$, and let the data qubits undergo $U_\theta$ with $\theta\in(-\pi/4,\pi/4)^n$, followed by ideal syndrome measurement and maximum-likelihood Pauli recovery (any argmax decoder, any admissible recovery vectors). If $\delta_*>0$, $\max_j|\tan2\theta_j|\le\delta_*$ and $\delta_*<\delta_{\mathrm{th}}=1/(e[(e+1)c(r-1)+1])$, then with $b=\frac12\log(\delta_{\mathrm{th}}/\delta_*)$,
--   $$1-F_e^{\mathrm{ML}}\le(2^k-1)^2\,n\,e^{-bd_Z}.$$
--
--   Differences from the source:
--   - encoding: a CSS code of Sec. II B with fixed logical matrices $O_X,O_Z$ → `CSSCode n mX mZ k`, bundling $H_X,H_Z,O_X,O_Z$ with full row rank, $H_ZH_X^\top=0$, (5) and (7)–(9); reason: the standing assumptions of Sec. II B as structure fields; the same codes
--   - encoding: the recovery $R^f_s=Z(\mathbf e)$ for some $\mathbf e$ with $\mathbf eH_X^\top=\mathbf s$, $\mathbf eO_X^\top=f(\mathbf s)$ (53)–(54) → every function `e` with `IsRecoveryFor C f e`; reason: the paper notes that the action does not depend on the choice of $\mathbf e$; the Lean statement holds for every admissible choice
--   - encoding: $F_e$ (29) of the logical channel $\Lambda^f$ on $\mathcal Q\cong(\mathbb C^2)^{\otimes k}$ with Kraus operators $K^f_s=R^f_s\Pi_sU_\theta\Pi_{\mathcal Q}$ (71) → `entFidelity (logicalChannel C θ e)`: the real part of (29) for the channel with Kraus operators $V^\dagger K_sV$, $V|\alpha\rangle=|\bar\alpha\rangle_Z$; reason: $K_s$ maps $\mathcal Q$ into $\mathcal Q$, so these are the Kraus operators (71) written in the logical Z basis; (29) is a real number
--   - reading: $d_Z=\min\{\mathrm{wt}(\mathbf e):\mathbf eH_X^\top=0,\ \mathbf eO_X^\top\neq0\}$ (16), a minimum over a set nonempty only when $k\ge1$ → `CSSCode.dZ` (`sInf` in ℕ) with the hypothesis $1\le k$; reason: $d_Z$ is defined only for $k\ge1$; every code to which the paper applies the statement has $k\ge1$
--   - reading: "before using this assumption" ($k_i\le k_0$), for each code $\mathcal Q_i$ of a family as in Theorem 1 → one code with all hypotheses of Theorem 1 except $k\le k_0$ ($k\ge1$ kept) and except $n_i\to\infty$; reason: (68) is a per-code bound; stating it for one arbitrary code gives it for every $i$ of every such family
--   - encoding: constants $r$, $c$ bounding the row and column weights of $H_X$, $H_Z$ → `r c : ℕ`; reason: row and column weights are integers, so a real bound $r$ (resp. $c$) is the same condition as $\lfloor r\rfloor$ (resp. $\lfloor c\rfloor$); every constant built from $r$, $c$ ($\Delta_0$, $\delta_{\mathrm{th}}$, $t^r$) is monotone in the direction that makes the natural-number statement imply the real one
-- source:
--   Tamiya, Koashi, Proof of a positive coherent-error threshold for topological quantum codes, arXiv:2609.20708v1, Eq. (68), p. 7

import Mathlib
import Definitions.hex_49.hex_85.Def_CoherentZThreshold_Polymer

open Matrix Filter Topology

namespace CoherentZThreshold

/-- **Eq. (68)** (p. 7). For a single CSS `(r, c)`-QLDPC code with `k ≥ 1`, `r ≥ 2`, `c ≥ 1`, angles
in `(−π/4, π/4)`, `max_j |tan 2θ_j| ≤ δ_* < δ_th` with `δ_* > 0`, and every maximum-likelihood decoder
(with any admissible recovery), `1 − F_e^ML ≤ (2^k − 1)² n e^{−b d_Z}` with `b = ½ log(δ_th/δ_*)`. -/
theorem eq_68 {n mX mZ k : ℕ} (C : CSSCode n mX mZ k)
    (r c : ℕ) (hr : 2 ≤ r) (hc : 1 ≤ c) (hC : C.IsQLDPC r c) (hk : 1 ≤ k)
    (θ : Fin n → ℝ) (hθ : ∀ j, |θ j| < Real.pi / 4)
    (δs : ℝ) (hδs : 0 < δs) (htan : ∀ j, |Real.tan (2 * θ j)| ≤ δs) (hδth : δs < deltaTh r c)
    (uhat : F2Vec mX → F2Vec k) (e : F2Vec mX → F2Vec n) (hML : IsMLDecoder C θ uhat)
    (he : IsRecoveryFor C uhat e) :
    1 - entFidelity (logicalChannel C θ e) ≤
      ((2 : ℝ) ^ k - 1) ^ 2 * (n : ℝ) * Real.exp (-(1 / 2 * Real.log (deltaTh r c / δs)) * (C.dZ : ℝ)) := by sorry

end CoherentZThreshold

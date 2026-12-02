-- Prove2me | Theorems.hex_06.hex_05.Thm_LeCun1988_lecun_net
-- name    : LeCun1988.lecun_net
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:01:33.032626+00:00
-- url     : https://prove2.me/theorems/0605c335-adb3-540a-90ec-f33fd7079f66
-- title:
--   Sigmoid-type layers with squared error (eqs. 5-9)
-- statement:
--   Layers $X(k+1)=\sigma(W(k)X(k))$ on $\mathbb R^n$ (componentwise, $\sigma$ differentiable with derivative $\sigma'$), error $\sum_i(D_i-X(N)_i)^2$. With $b(N)=2(D-X(N))$, $y(k)=\sigma'(W(k)X(k))\odot b(k+1)$ and $b(k)=W(k)^\top y(k)$, the derivative of the error in $W(k)$ is $V\mapsto-\sum_i y(k)_i(VX(k))_i$: the gradient is $-y(k)X(k)^\top$, so gradient descent is update (9).
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf eqs. (5)-(9)

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lecun_net {n : ℕ} {σ σ' : ℝ → ℝ} (hσ : ∀ t, HasDerivAt σ (σ' t) t) (D x0 : Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N k : ℕ} (hk : k < N) :
    HasFDerivAt (fun V => sqerr D (forward (netF σ) x0 (Function.update W k V) N))
      (-((cov (yvec σ' D (forward (netF σ) x0 W) W N k)).comp
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (forward (netF σ) x0 W k)))) (W k) := by sorry
end LeCun1988

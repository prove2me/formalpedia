-- Prove2me | Theorems.hex_3e.hex_a1.Thm_LeCun1988_lecun_sigmoid
-- name    : LeCun1988.lecun_sigmoid
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-02T10:01:44.637795+00:00
-- url     : https://prove2.me/theorems/3ea1b23b-f065-5977-8dc9-8ded3fb92d71
-- title:
--   Logistic sigmoid case
-- statement:
--   The previous item for $\sigma(t)=1/(1+e^{-t})$ with $\sigma'=\sigma(1-\sigma)$.
-- source:
--   Y. LeCun, A Theoretical Framework for Back-Propagation, Proc. 1988 Connectionist Models Summer School (Morgan Kaufmann), pp. 21-28, http://yann.lecun.com/exdb/publis/pdf/lecun-88.pdf eqs. (5)-(9) with the logistic sigmoid

import Definitions.hex_56.hex_82.Def_LeCun1988_Defs
import Mathlib

namespace LeCun1988
theorem lecun_sigmoid {n : ℕ} (D x0 : Fin n → ℝ)
    (W : ℕ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {N k : ℕ} (hk : k < N) :
    HasFDerivAt (fun V => sqerr D (forward (netF Real.sigmoid) x0 (Function.update W k V) N))
      (-((cov (yvec (fun t => Real.sigmoid t * (1 - Real.sigmoid t)) D
          (forward (netF Real.sigmoid) x0 W) W N k)).comp
          (ContinuousLinearMap.apply ℝ (Fin n → ℝ) (forward (netF Real.sigmoid) x0 W k)))) (W k) := by sorry
end LeCun1988

-- Prove2me | Theorems.hex_2d.hex_ae.Thm_ElliottHalberstam_sum_psiMod_sub_thetaMod_le
-- name    : ElliottHalberstam.sum_psiMod_sub_thetaMod_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:31:16.778288+00:00
-- url     : https://prove2.me/theorems/2dae11f5-2958-53d3-af6f-a8d420b41acd
-- title:
--   Proper prime powers in residue classes, on average over q ≤ Q
-- statement:
--   Let $x \ge 1$, $Q \in \mathbb{N}$, a class $a_q \in \mathbb{Z}/q\mathbb{Z}$ for each $q$, and $T > 0$. With $\ell = 2 + \log x$,
--   $$\sum_{q=1}^{Q} \big(\psi(x; q, a_q) - \vartheta(x; q, a_q)\big) \le 2\ell^2\Big(Q(T+1) + \frac{8x\ell^2}{T}\Big).$$
--
--   _Role:_ shows that proper prime powers contribute negligibly on average, so the $\psi$ and $\vartheta$ forms of $EH(\theta)$ agree.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean#L189-L236

import Mathlib
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction
open ElliottHalberstam

theorem ElliottHalberstam.sum_psiMod_sub_thetaMod_le {x : ℝ} (hx : 1 ≤ x) (Q : ℕ) (a : ∀ q : ℕ, ZMod q) {T : ℝ}
    (hT : 0 < T) :
    ∑ q ∈ Icc 1 Q, (psiMod x q (a q) - thetaMod x q (a q)) ≤
      2 * (2 + Real.log x) ^ 2 * (Q * (T + 1) + 8 * x * (2 + Real.log x) ^ 2 / T) := by sorry

-- Prove2me | Theorems.hex_07.hex_07.Thm_NatInvMeasMWU_claim_5_3_2_core_ergodic
-- name    : NatInvMeasMWU.claim_5_3_2_core_ergodic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:44:17.503698+00:00
-- url     : https://prove2.me/theorems/0707146b-4ab5-5ff0-b770-1e1e0225fca5
-- title:
--   Claim 5.3.2: ergodicity of Lebesgue measure on the core interval for the conjugate map
-- statement:
--   Let $F(y) = y + b - \dfrac{1}{e^{-ay}+1}$ with $27.5 \le a \le 40$, $1/4 \le b \le 1/2$, critical points $y_l < y_r$ and fixed point $y_f$, and assume the Misiurewicz coincidences $F^2(y_r) = y_l$ and $F^3(y_l) = y_f$. Let $K = [F(y_r), F(y_l)]$ be the core interval and $\lambda$ Lebesgue measure.
--
--   Then Lebesgue measure on the core is ergodic for $F$: for every measurable $A \subseteq \mathbb R$ which is completely invariant, $F^{-1}(A) = A$,
--
--   $$
--   \lambda(K \cap A) = 0 \qquad\text{or}\qquad \lambda(K \setminus A) = 0 .
--   $$
--
--   This is the ergodicity half of Misiurewicz's theorem for the conjugate MWU map. In Misiurewicz's argument it follows from three facts: there are no homtervals (intervals on which every iterate is monotone); almost every orbit returns infinitely often to a fixed distance from the finite postcritical set; and Koebe's distortion lemma holds for maps with negative Schwarzian derivative. Together these show that an invariant set of positive measure has full density on some interval, and the images of that interval eventually cover $K$.
-- source:
--   M. Misiurewicz, Absolutely continuous measures for certain maps of an interval, Publ. Math. IHÉS 53 (1981), Theorem (1.3) and Section 6 (ergodicity of the absolutely continuous measure; no homtervals Theorem (4.6), Koebe-type Lemma (4.3)); applied to the conjugate MWU map F of arXiv:2607.21805v1, eq. (12) p. 9, Claim 5.3.2 pp. 14-15

import Mathlib
import Definitions.hex_2a.hex_44.Def_NatInvMeasMWU_Basic
import Definitions.hex_b3.hex_9d.Def_NatInvMeasMWU_Interval
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace NatInvMeasMWU

theorem claim_5_3_2_core_ergodic (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ A : Set ℝ, MeasurableSet A → Fconj a b ⁻¹' A = A →
      volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ A) = 0 ∨
        volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) \ A) = 0 := by
  sorry

end NatInvMeasMWU

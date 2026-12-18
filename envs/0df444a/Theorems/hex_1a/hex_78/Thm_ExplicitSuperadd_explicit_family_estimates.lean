-- Prove2me | Theorems.hex_1a.hex_78.Thm_ExplicitSuperadd_explicit_family_estimates
-- name    : ExplicitSuperadd.explicit_family_estimates
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:04.703677+00:00
-- url     : https://prove2.me/theorems/1a784d9f-977e-5d08-8ff6-ce3427c921db
-- title:
--   Estimates for the explicit family $\Phi_r$ (Eqs. (66)-(68)): Table II constraints, $\operatorname{Tr}F/Q_r^{2r}<10^{-6}$, $\overline{\Phi}_r=\Phi_r$, bounds (68)
-- statement:
--   For each integer $r\ge1$ let $M=2^{27}$, $\gamma=1-10^{-6}$, $C_1=2\times10^8$, $k=M^r$, $A_r=(M+9)^r-M^r$, $\theta=\frac{10001}{10000}$, $P_r=\big(2\lceil\sqrt{C_1}k\rceil\big)^{k(k-1)}$, $C_{2,r}=10001\sqrt2\sqrt{(M+9)^r-M^r}$, $L_r=\big\lceil\frac{\log(2P_r/10^{-6})}{2\log\theta}\big\rceil$, $q_r=2+\big\lceil L_r[4\log_2(4M-1)+2\log_2k]\big\rceil$ (66), $Q_r=2^{q_r}$, $B_L=(4M-1)^{4L}+1$; let $F$ be the operator (14) of the tensor adder family $U_I=T_{i_1}\otimes\cdots\otimes T_{i_r}$ ($Q=Q_r$, $C_2=C_{2,r}$, $L=L_r$), and $\Phi_r=\Phi^{(k)}_{n,H}$ with $n=Q_r^{2r}$ and $H=\sqrt\gamma(I+F)^{-1/2}$. Then:
--
--   - these choices satisfy $C_{2,r}>\sqrt{C_1A_r}$, $L_r\ge1$, $P_r\theta^{-2L_r}\le10^{-6}/2$ and $Q_r>B_{L_r}k^{2L_r}$;
--   - $\dfrac{\operatorname{Tr}F}{Q_r^{2r}}\le P_r\theta^{-2L_r}\Big[1+\dfrac{B_{L_r}}{Q_r}\Big(\dfrac{k(k-1)}{A_r}\Big)^{L_r}\Big]<10^{-6}$ (67);
--   - $\overline\Phi_r=\Phi_r$;
--   - with $C_r=\frac{C_{2,r}}{\sqrt{C_1}-\sqrt2}$ and $s=\frac{\gamma^2}{(1+10^{-6})^2}$: $H_{\min}(\Phi_r)\ge\log k-\log\big(1+\frac{\gamma^2C_r^2}{k}\big)$ and $H_{\min}(\Phi_r^{\otimes2})\le2\log k-r\,d_M(s)$ (68).
--
--   Differences from the source:
--   - encoding: θ^{−2L_r}, 10^{−6} → (θ^{2L_r})^{−1}, 1/10^6; reason: same numbers
--   - encoding: ⌈·⌉ in L_r and q_r → natural-number ceiling ⌈·⌉₊; reason: the arguments are positive
--   - encoding: Tr F → Re Tr F; reason: F ≥ 0, so Tr F is real
--   - encoding: F = ∑_{V ∈ W_k} (A(V)/(C₂k))^{2L} → a finsum over the set W_k; reason: W_k is finite, so the finsum is the ordinary finite sum
--   - encoding: Hmin(Φ) = min_{ρ ∈ S_n} H(Φ(ρ)) → sInf of the output entropies over density matrices; reason: the set is nonempty and bounded below by 0 and the minimum is attained, so inf = min
--   - encoding: Φ_r^{⊗2} on (ℂ^n)^{⊗2}, Φ̄_r → QFairEx.kronMap Φ_r Φ_r on pairs of indices; Φ̄_r(X) = conj(Φ_r(conj X)) as maps on all matrices; reason: the published tensor product of maps and the definition in ExplicitSuperadd.Channels
-- source:
--   H.-C. Cheng, B. Lovitz and P. Wu, arXiv:2609.26743v2, Supplemental Material, Proof of the main theorem, Eqs. (66)-(68), pp. 12-13 (PDF 17-18)

import Definitions.hex_3a.hex_64.Def_QFairEx_kronMap
import Definitions.hex_c8.hex_93.Def_ExplicitSuperadd_Channels
import Definitions.hex_00.hex_78.Def_ExplicitSuperadd_MeasuredChannel
import Definitions.hex_de.hex_96.Def_ExplicitSuperadd_TwoCopy
import Definitions.hex_37.hex_d5.Def_ExplicitSuperadd_Adders
import Definitions.hex_7d.hex_51.Def_ExplicitSuperadd_FinalParams

set_option autoImplicit false

namespace ExplicitSuperadd

open Matrix

/-- Estimates for the explicit family `Φ_r` (Proof of the main theorem, Eqs. (66)-(68)),
arXiv:2609.26743v2, Supplement pp. 12-13 (PDF 17-18). With the parameters of Table II
(`M = 2^27`, `γ = 1 − 10^{-6}`, `C₁ = 2 × 10^8`, `k = M^r`, `A_r = (M+9)^r − M^r`, `θ = 10001/10000`,
`P_r = (2⌈√C₁ k⌉)^{k(k−1)}`, `C_{2,r} = 10001 √2 √A_r`, `L_r = ⌈log(2P_r/10^{-6})/(2 log θ)⌉`,
`q_r = 2 + ⌈L_r[4 log₂(4M−1) + 2 log₂ k]⌉` (66), `Q_r = 2^{q_r}`), for every integer `r ≥ 1`:
(a) `C_{2,r} > √(C₁ A_r)`, `L_r ≥ 1`, `P_r θ^{−2L_r} ≤ 10^{-6}/2` and `Q_r > B_{L_r} k^{2L_r}`;
(b) `Tr F / Q_r^{2r} ≤ P_r θ^{−2L_r} [1 + (B_{L_r}/Q_r)(k(k−1)/A_r)^{L_r}] < 10^{-6}` (67);
(c) `Φ̄_r = Φ_r`; and (d) with `C_r = C_{2,r}/(√C₁ − √2)` and `s = γ²/(1 + 10^{-6})²`,
`Hmin(Φ_r) ≥ log k − log(1 + γ²C_r²/k)` and `Hmin(Φ_r^{⊗2}) ≤ 2 log k − r d_M(s)` (68). -/
theorem explicit_family_estimates (r : ℕ) (hr : 1 ≤ r) :
    (Real.sqrt (C1fin * (Ar r : ℝ)) < C2r r ∧ 1 ≤ Lr r ∧
      Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) ≤ (1 / 10 ^ 6) / 2 ∧
      (BL Mfin (Lr r) : ℝ) * (kr r : ℝ) ^ (2 * Lr r) < (Qr r : ℝ)) ∧
    ((Fr r).trace.re / (Qr r : ℝ) ^ (2 * r) ≤
        Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
          (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
            ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) ∧
      Pr r * ((thetaFin ^ (2 * Lr r))⁻¹) *
          (1 + (BL Mfin (Lr r) : ℝ) / (Qr r : ℝ) *
            ((kr r : ℝ) * ((kr r : ℝ) - 1) / (Ar r : ℝ)) ^ (Lr r)) < 1 / 10 ^ 6) ∧
    chanConj (PhiR r) = PhiR r ∧
    (Real.log (kr r) - Real.log (1 + gammaFin ^ 2 *
        (C2r r / (Real.sqrt C1fin - Real.sqrt 2)) ^ 2 / (kr r : ℝ)) ≤ hmin (PhiR r) ∧
      hmin (QFairEx.kronMap (PhiR r) (PhiR r)) ≤
        2 * Real.log (kr r) - (r : ℝ) * dk Mfin (sPar gammaFin (1 / 10 ^ 6))) := by sorry

end ExplicitSuperadd

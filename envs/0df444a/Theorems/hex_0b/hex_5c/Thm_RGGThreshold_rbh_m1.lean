-- Prove2me | Theorems.hex_0b.hex_5c.Thm_RGGThreshold_rbh_m1
-- name    : RGGThreshold.rbh_m1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:34:42.120793+00:00
-- url     : https://prove2.me/theorems/0b5c9150-eb5c-5a56-87ab-0faf39d7f470
-- title:
--   Lemma 8.7, part 1: the $\sum M_{ij}^2e_ie_j$ term against $\mathbb E Y'$
-- statement:
--   Let $M=\mathrm{rbtM}$, $\kappa=\mathrm{rbtKap}$ as in Section 8, assume $\mathrm{RbtHyp}(K,C_1,B_1)$ with $K\ge0$, $C_1\ge 0$, $0<p\le 1/3$, $Q\ge z_p+1$, $d>0$, $r\le 1$ and $nL\ge1$. Then
--   $$\tfrac12\mathrm{Var}(X)-\mathbb E Y'=\mathrm{qfHalfVar}(M,m,e)-\sum_{ij}\kappa_{ij}e_ie_j\le \tfrac d4Q\,n\,E_bT_m+\tfrac d4n^2G_RE_b^2+2\sum_i(e_i-m_i^2)\Big(\big(\sum_jM_{ij}m_j\big)^2-\sum_jM_{ij}^2m_j^2\Big).$$
--   Proof: expand the half-variance using symmetry of $M$, drop $-\sum M_{ij}^2m_i^2m_j^2\le0$, and compare $M_{ij}^2$ with $(\kappa_{ij}+\kappa_{ji})/2$ entrywise ($\frac d4(G^2-g)$ with $G=\lambda+q$), using the $\mathcal E_w$ tail sums. Here $L=\log n$, and the explicit error quantities are: $r=\sqrt d\cdot 10\sqrt{nL}/d$, $\rho=10\sqrt{nL}/d$, $E_1=C_1L^{B_1}(\log d)^{B_1}n/(d\sqrt d)$, $E_2=C_1L^{B_1}(\log d)^{B_1}\sqrt n/(d\sqrt d)$, $\gamma=300Q^4(K+2)r$, $G_R=\gamma(\gamma+2Q)+10(2Q+1)^3r$, $E_b=(1+Q^2)/d+E_2$, $T_m=\big(2Q(K\sqrt{pnL}+p)+Q\cdot 4Q^2(K\sqrt{p^2nL}+2p)\big)/d+E_2\cdot 2QKpn$, $S_U=\frac{\sqrt d}{2}\big(2Q\rho\cdot 3Q^2Kp^2n+E_1\cdot 2QKpn+\gamma(2QKpn(1/\sqrt d+2Q\rho)+nE_1)\big)$, $U_M=\frac{\sqrt d}{2}\big(2Q^3\rho+E_1Q+\gamma(Q(1/\sqrt d+2Q\rho)+E_1)\big)$, $A_b=\frac32Q^2(K+2)p\sqrt{nL}$, $d_m=2Q^2\rho+E_1$, $d_s=E_2+d_m(2Q/\sqrt d+d_m)$, $B_t=\frac34Q^4Kp^2n$, $s_B=(1+2Q^2)/d$ and
--   $$\Delta=2d_s\big((A_b+S_U)^2+2B_t+2U_MS_U\big)+2s_B\big(S_U(2A_b+S_U)+(U_M+Q^2)S_U\big).$$
--   (These are written as `let` bindings in the formal statement.)
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480 (held version), Lemma 8.7 (½Var − EY), Section 8.3

import Mathlib
import Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf

open MeasureTheory

namespace RGGThreshold

theorem rbh_m1 : ∀ (K C₁ : ℝ) (B₁ n : ℕ) (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ) (Q : ℝ),
    let rr : ℝ := Real.sqrt d * (10 * Real.sqrt (n * Real.log n) / d)
    let rho : ℝ := 10 * Real.sqrt (n * Real.log n) / d
    let E1 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)
    let E2 : ℝ := C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)
    let gam : ℝ := 300 * Q ^ 4 * (K + 2) * rr
    let GR : ℝ := gam * (gam + 2 * Q) + 10 * (2 * Q + 1) ^ 3 * rr
    let Ebd : ℝ := (1 + Q * Q) / d + E2
    let Tmd : ℝ := (2 * Q * (K * Real.sqrt (p * n * Real.log n) + p) +
      Q * (4 * Q ^ 2 * (K * Real.sqrt (p ^ 2 * n * Real.log n) + 2 * p))) / d +
      E2 * (2 * Q * (K * p * n))
    let SUd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (3 * Q ^ 2 * (K * p ^ 2 * n)) +
      E1 * (2 * Q * (K * p * n)) +
      gam * (2 * Q * (K * p * n) * (1 / Real.sqrt d + 2 * Q * rho) + n * E1))
    let UMd : ℝ := Real.sqrt d / 2 * (2 * Q * rho * (Q * Q) + E1 * Q +
      gam * (Q * (1 / Real.sqrt d + 2 * Q * rho) + E1))
    let Abd : ℝ := 3 / 2 * Q ^ 2 * (K + 2) * (p * Real.sqrt (n * Real.log n))
    let dmd : ℝ := Q * (2 * Q * rho) + E1
    let dsd : ℝ := E2 + dmd * (2 * Q / Real.sqrt d + dmd)
    let Btd : ℝ := 3 / 4 * Q ^ 4 * (K * p ^ 2 * n)
    let sBd : ℝ := (1 + Q * (2 * Q)) / d
    let Dlt : ℝ := 2 * dsd * ((Abd + SUd) ^ 2 + 2 * Btd + 2 * UMd * SUd) +
      2 * sBd * (SUd * (2 * Abd + SUd) + (UMd + Q ^ 2) * SUd)
    0 ≤ K → 0 < p → p ≤ 1 / 3 → zp p + 1 ≤ Q → RbtHyp K C₁ B₁ p d H v W m e f → 0 ≤ C₁ →
    rr ≤ 1 → 1 ≤ (n : ℝ) * Real.log n → 0 < d →
    qfHalfVar (rbtM p d H v W) m e - qfMeanY (rbtKap p d H v W) e ≤
      d / 4 * Q * (n * (Ebd * Tmd)) + d / 4 * (n * (n * (GR * Ebd ^ 2))) +
      2 * ∑ i, (e i - m i ^ 2) * ((∑ j, rbtM p d H v W i j * m j) ^ 2 -
        ∑ j, rbtM p d H v W i j ^ 2 * m j ^ 2) := by sorry

end RGGThreshold

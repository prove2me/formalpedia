-- Prove2me | Theorems.hex_30.hex_77.Thm_PiNormality_PaperAnalysis_simplex_asymptotics
-- name    : PiNormality.PaperAnalysis.simplex_asymptotics
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:34:46.775929+00:00
-- url     : https://prove2.me/theorems/307740ee-e1c1-5dba-8086-fb62a36ad4d8
-- title:
--   Simplex asymptotics for interpolation rows and polynomial labels
-- statement:
--   For $K\ge1$, positive rational $v_0,\theta$, positive real $A$, and integers $q_1,\ldots,q_m\ge2$, write $w_i=\lceil\log q_i\rceil$. At height $H$ the row count divided by $H^{m+1}$ tends to $K\theta^m/((m+1)!v_0\prod_i w_i)$. The number of nonnegative integral labels of weight at most $AH$, divided by $H^m$, tends to $A^m/(m!\prod_i w_i)$. The mean normalized row weight lies between $0$ and $\theta$ for every $H>0$. These constants determine the dimensions used in the interpolation argument.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPaperAnalysis.lean#L419-L448

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent

theorem PiNormality.PaperAnalysis.simplex_asymptotics {m : ℕ} (K : ℕ) (v0 theta : ℚ)
    (q : Fin m → ℕ) {A : ℝ} (hK : 0 < K) (hv : 0 < v0) (hθ : 0 < theta)
    (hq : ∀ i, 2 ≤ q i) (hA : 0 < A) :
    Tendsto (fun H : ℝ => MatrixCounting.rowCount K v0 theta q H / H^(m+1)) atTop
      (𝓝 ((K:ℝ)*(theta:ℝ)^m / (((m+1).factorial:ℝ)*(v0:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    Tendsto (fun H : ℝ =>
      ((realWeightedSimplex (MatrixArithmetic.logWeights q) (A*H)).card:ℝ) / H^m) atTop
      (𝓝 (A^m / ((m.factorial:ℝ)*∏ i, MatrixArithmetic.logWeights q i))) ∧
    ∀ H : ℝ, 0<H → 0 ≤ MatrixArithmetic.meanRowWeight K v0 theta q H ∧
      MatrixArithmetic.meanRowWeight K v0 theta q H ≤ (theta:ℝ) := by sorry

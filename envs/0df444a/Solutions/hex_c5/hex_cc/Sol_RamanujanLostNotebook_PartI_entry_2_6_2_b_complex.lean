-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_2_6_2_b_complex
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:20:15.399085+00:00
-- url     : https://prove2.me/submissions/8c68d394-9fd9-470e-964f-5dceeeff0251

import Definitions.hex_dc.hex_4b.Def_RamanujanLostNotebook_PartI_ch02_ch02R
import Definitions.hex_44.hex_7f.Def_RamanujanLostNotebook_PartI_ch02_ch02T1
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_4d.hex_d2.Def_RamanujanLostNotebook_PartI_shared_rrG
import Definitions.hex_3e.hex_0d.Def_RamanujanLostNotebook_PartI_shared_rrH
import Definitions.hex_19.hex_3a.Def_RamanujanLostNotebook_PartI_shared_thetaChi
import Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_2_6_2_b_complex`

Title: Complex fifth-power relation for R(q^2).
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 2, Entry 2.6.2, p. 81, eq. (2.6.16).
Follows from: no complex rnote theorem. Real analogue: `RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization` (for `0 < q < 1`: `R (q ^ 2) ^ 5 = k ^ 2 / ((1 - k)/(1 + k))`, which clears to `R2 ^ 5 (1 - k) = k ^ 2 (1 + k)`); statement: none (`RNotes/PartI/Chapter02/Statements.lean` holds only source locators).
Difference: the node is a complex-variable identity (`z : ℂ`, `z.re < 0`, `q = Complex.exp z`, fifth root `Complex.exp (z / 5)`, R as `ch02R q r = r * rrH q / rrG q`); rnote Chapter 2 works only with real `0 < q < 1`. No rnote theorem states this complex identity, so the node does not follow from rnote as is.
Difference: the node is the denominator-free form `Rq2 ^ 5 * (1 - k) = k ^ 2 * (1 + k)`; rnote's form divides by `(1 - k)/(1 + k)`.
Difference: extra conjuncts `rrG (exp z) ≠ 0`, `rrG (exp z ^ 2) ≠ 0`.
Note: the rnote module `RNotes.PartI.Chapter02.Entry_2_6_2` (or a module it imports) does not compile at the pinned toolchain, so it is not imported here; the stub compiles on its own. Import it once it builds.
-/
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open scoped Topology BigOperators

private theorem p262bc_poch (w : ℂ) (n : ℕ) :
    qPoch w w n = RNotes.Upstream.finiteQPochhammer w n := by
  induction n with
  | zero =>
      simp [qPoch, RNotes.Upstream.finiteQPochhammer,
        RNotesQseries.qPochhammer]
  | succ n ih =>
      change (∏ j ∈ Finset.range (n + 1), (1 - w * w ^ j)) =
        RNotes.Upstream.finiteQPochhammer w n * (1 - w ^ (n + 1))
      rw [Finset.prod_range_succ]
      change qPoch w w n * (1 - w * w ^ n) = _
      rw [ih, pow_succ, mul_comm (w ^ n) w]

private theorem p262bc_G (w : ℂ) : rrG w = RNotes.PartI.Chapter03.G w := by
  unfold rrG RNotes.PartI.Chapter03.G
  apply tsum_congr
  intro n
  rw [p262bc_poch, pow_two]

private theorem p262bc_H (w : ℂ) : rrH w = RNotes.PartI.Chapter03.H w := by
  unfold rrH RNotes.PartI.Chapter03.H
  apply tsum_congr
  intro n
  rw [p262bc_poch, show n ^ 2 + n = n * (n + 1) by ring]

/-- Product normalization with the specified fifth root as the variable. -/
private noncomputable def p262bcU (r : ℂ) : ℂ :=
  r * ((movingProduct 5 25 r * movingProduct 20 25 r) /
    (movingProduct 10 25 r * movingProduct 15 25 r))

private noncomputable def p262bcV (r : ℂ) : ℂ := p262bcU (r^2)

private noncomputable def p262bcK (r : ℂ) : ℂ :=
  p262bcU r * p262bcV r ^ 2

/-- Cleared second fifth-power identity, including at the origin. -/
private noncomputable def p262bcF (r : ℂ) : ℂ :=
  p262bcV r ^ 5 * (1 - p262bcK r) -
    p262bcK r ^ 2 * (1 + p262bcK r)

private theorem p262bc_U_eq (r : ℂ) :
    p262bcU r = r * RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC (r^5) := by
  unfold p262bcU RNotes.PartI.Chapter03.RRThetaBridge.rrUnitC movingProduct
  simp only [← pow_mul]

private theorem p262bc_chR (r : ℂ) (hr : ‖r‖ < 1) :
    ch02R (r^5) r = p262bcU r := by
  have h5 : ‖r^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  rw [p262bc_U_eq, ch02R, p262bc_H, p262bc_G, mul_div_assoc,
    RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_eq_rrUnitC (r^5) h5]

private theorem p262bc_U_diff (r : ℂ) (hr : ‖r‖ < 1) :
    DifferentiableAt ℂ p262bcU r := by
  have hprod (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      DifferentiableAt ℂ (movingProduct a b) r :=
    differentiableAt_movingProduct a b ha hb hr
  have hn : DifferentiableAt ℂ
      (fun w => movingProduct 5 25 w * movingProduct 20 25 w) r :=
    (hprod 5 25 (by decide) (by decide)).mul
      (hprod 20 25 (by decide) (by decide))
  have hd : DifferentiableAt ℂ
      (fun w => movingProduct 10 25 w * movingProduct 15 25 w) r :=
    (hprod 10 25 (by decide) (by decide)).mul
      (hprod 15 25 (by decide) (by decide))
  have hd0 : movingProduct 10 25 r * movingProduct 15 25 r ≠ 0 :=
    mul_ne_zero (movingProduct_ne_zero 10 25 (by decide) (by decide) hr)
      (movingProduct_ne_zero 15 25 (by decide) (by decide) hr)
  unfold p262bcU
  exact differentiableAt_id.mul (hn.div hd hd0)

private theorem p262bcF_analytic :
    AnalyticOnNhd ℂ p262bcF (Metric.ball (0 : ℂ) 1) := by
  apply DifferentiableOn.analyticOnNhd _ Metric.isOpen_ball
  intro r hr
  have hn : ‖r‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hr
  have hn2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hn (by decide)
  have hu := p262bc_U_diff r hn
  have hid : DifferentiableAt ℂ (fun w : ℂ => w) r := differentiableAt_id
  have hv : DifferentiableAt ℂ p262bcV r := by
    unfold p262bcV
    exact (p262bc_U_diff (r^2) hn2).comp r (hid.pow 2)
  have hk : DifferentiableAt ℂ p262bcK r := by
    unfold p262bcK
    exact hu.mul (hv.pow 2)
  have h1 : DifferentiableAt ℂ (fun _ : ℂ => (1 : ℂ)) r :=
    differentiableAt_const (1 : ℂ)
  have hf : DifferentiableAt ℂ p262bcF r := by
    unfold p262bcF
    exact ((hv.pow 5).mul (h1.sub hk)).sub
      ((hk.pow 2).mul (h1.add hk))
  exact hf.differentiableWithinAt

private theorem p262bc_R_cast (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    (R (x^5) : ℂ) = p262bcU (x : ℂ) := by
  have h50 : 0 < x^5 := pow_pos hx 5
  have h51 : x^5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have ha : |x^5| < 1 := by simpa only [abs_of_pos h50] using h51
  have hroot : (x^5)^((1:ℝ)/5) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
    norm_num
  rw [p262bc_U_eq, RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit _ h50 h51,
    hroot, Complex.ofReal_mul,
    RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR_cast _ ha, Complex.ofReal_pow]

private theorem p262bcF_real (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    p262bcF (x : ℂ) = 0 := by
  have hx20 : 0 < x^2 := pow_pos hx 2
  have hx21 : x^2 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  have hx50 : 0 < x^5 := pow_pos hx 5
  have hx51 : x^5 < 1 := pow_lt_one₀ hx.le hx1 (by decide)
  let u := R (x^5)
  let v := R ((x^5)^2)
  let k := u * v^2
  have hp := RNotes.PartI.Chapter02.T1RRAnalytic.k_parameterization
    (x^5) hx50 hx51
  change 0 < k ∧ k < 1 ∧ u^5 = k * ((1-k)/(1+k))^2 ∧
    v^5 = k^2 / ((1-k)/(1+k)) at hp
  obtain ⟨hk0, hk1, _, hV5⟩ := hp
  have hplus : 0 < 1 + k := by linarith only [hk0]
  have hminus : 0 < 1 - k := sub_pos.mpr hk1
  have hratio : (1-k)/(1+k) ≠ 0 := div_ne_zero hminus.ne' hplus.ne'
  have hm : v^5 * ((1-k)/(1+k)) = k^2 :=
    (eq_div_iff hratio).mp hV5
  have hm' : (v^5 * (1-k))/(1+k) = k^2 := by
    simpa only [mul_div_assoc] using hm
  have hclear : v^5 * (1-k) = k^2 * (1+k) :=
    (div_eq_iff hplus.ne').mp hm'
  dsimp only [k,u,v] at hclear
  have hu := p262bc_R_cast x hx hx1
  have hv : (R ((x^5)^2) : ℂ) = p262bcV (x : ℂ) := by
    simpa only [p262bcV, Complex.ofReal_pow,
      show (x^2)^5 = (x^5)^2 by ring] using p262bc_R_cast (x^2) hx20 hx21
  have hc := congrArg (fun y : ℝ => (y : ℂ)) hclear
  push_cast at hc
  rw [hu, hv] at hc
  unfold p262bcF p262bcK
  exact sub_eq_zero.mpr hc

private theorem p262bcF_zero (r : ℂ) (hr : ‖r‖ < 1) : p262bcF r = 0 := by
  have hcl : (0 : ℂ) ∈ closure
      ({w : ℂ | p262bcF w = (fun _ : ℂ => (0 : ℂ)) w} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let x : ℝ := min (ε / 2) (1 / 2)
    have hx : 0 < x := lt_min (by linarith) (by norm_num)
    have hx1 : x < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hxε : x < ε := (min_le_left _ _).trans_lt (by linarith)
    have hxC0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
    refine ⟨(x : ℂ), ⟨p262bcF_real x hx hx1, ?_⟩, ?_⟩
    · simpa only [Set.mem_singleton_iff] using hxC0
    · rw [dist_comm, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx]
      exact hxε
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) (Metric.ball (0 : ℂ) 1) :=
    fun _ _ => analyticAt_const
  have he := p262bcF_analytic.eqOn_of_preconnected_of_mem_closure hzero
    (convex_ball (0 : ℂ) 1).isPreconnected (Metric.mem_ball_self (by norm_num)) hcl
  exact he (by simpa only [Metric.mem_ball, dist_zero_right] using hr)

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (R)
open RNotes.PartI.Chapter02.ProductDerivative
  (movingProduct movingProduct_ne_zero differentiableAt_movingProduct)
open scoped Topology BigOperators
theorem solution (z : ℂ) (hz : z.re < 0) :
    rrG (Complex.exp z) ≠ 0 ∧
    rrG ((Complex.exp z) ^ 2) ≠ 0 ∧
    let q := Complex.exp z
    let r := Complex.exp (z / 5)
    let Rq := ch02R q r
    let Rq2 := ch02R (q ^ 2) (r ^ 2)
    let k := Rq * Rq2 ^ 2
    Rq2 ^ 5 * (1 - k) = k ^ 2 * (1 + k) := by
  let r : ℂ := Complex.exp (z / 5)
  let q : ℂ := Complex.exp z
  have hr : ‖r‖ < 1 := by
    dsimp only [r]
    rw [Complex.norm_exp, Real.exp_lt_one_iff]
    have he : (z / 5).re = z.re / 5 := by
      norm_num [Complex.div_re] <;> ring
    rw [he]
    linarith
  have hr2 : ‖r^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hq5 : r^5 = q := by
    dsimp only [r, q]
    rw [← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hq : ‖q‖ < 1 := by
    rw [← hq5, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hG : rrG q ≠ 0 := by
    rw [p262bc_G]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk q hq
  have hG2 : rrG (q^2) ≠ 0 := by
    rw [p262bc_G]
    exact RNotes.PartI.Chapter03.RRConvergentBridge.G_ne_zero_disk (q^2) hq2
  have hU : ch02R q r = p262bcU r := by
    rw [← hq5]
    exact p262bc_chR r hr
  have hV : ch02R (q^2) (r^2) = p262bcV r := by
    rw [← hq5, show (r^5)^2 = (r^2)^5 by ring]
    exact p262bc_chR (r^2) hr2
  refine ⟨hG, hG2, ?_⟩
  change ch02R (q^2) (r^2) ^ 5 * (1 - ch02R q r * ch02R (q^2) (r^2)^2) =
    (ch02R q r * ch02R (q^2) (r^2)^2)^2 *
      (1 + ch02R q r * ch02R (q^2) (r^2)^2)
  rw [hU, hV]
  exact sub_eq_zero.mp (p262bcF_zero r hr)

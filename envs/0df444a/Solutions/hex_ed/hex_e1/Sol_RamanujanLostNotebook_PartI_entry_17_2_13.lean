-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:51:57.646295+00:00
-- url     : https://prove2.me/submissions/ce65318c-1cde-4179-989d-0577c75fc6c5

import Definitions.hex_76.hex_c5.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaQuotient
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_bd.hex_52.Def_RNotes_PartI_Chapter17_Entry_17_2_13
import Mathlib
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_13`

Title: Eta quotient identity at n=2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.13, p. 384.
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_13.entry_17_2_13` (module `RNotes.PartI.Chapter17.Entry_17_2_13`), which proves statement `RNotes.PartI.Chapter17.e17213` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set4u q 2 and v = set4v q 2 (prefactor exponents (5-2)/24 = 3/24 and (10-1)/24 = 9/24).
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. ch17EtaQuotient w a b c = eulerF (exp (a w)) / (exp (c w) * eulerF (exp (b w))) with complex eulerF q = qPochInf q q; rnote uses f q = (qPochhammerInfinity q q).re and real rpow q ^ c. For real w = Real.log q these are the same Euler product (real-valued at real arguments) and exp (c w) = q ^ c, so u and v are the complex casts of rnote's real u and v (unchecked in Lean).
Difference: none in the equation itself (same polynomial identity in u and v).
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open Set
open RNotes.PartI.Chapter17 (f rp set4u set4v)

private theorem entry17213_euler_prod (z : ℂ) :
    eulerF z = ∏' n : ℕ, (1 - z ^ (n + 1)) := by
  unfold eulerF qPochInf
  apply tprod_congr
  intro n
  rw [pow_succ']

private theorem entry17213_euler_ne (z : ℂ) (hz : ‖z‖ < 1) :
    eulerF z ≠ 0 := by
  change RNotes.qPochhammerInfinity z z ≠ 0
  exact RNotes.eulerPochhammerInfinity_ne_zero z hz

private theorem entry17213_euler_diff (z : ℂ) (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ eulerF z := by
  have he : eulerF = (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) :=
    funext entry17213_euler_prod
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  rw [he]
  exact ModularForm.differentiableOn_tprod_one_sub_pow.differentiableAt
    (Metric.isOpen_ball.mem_nhds hb)

private theorem entry17213_exp_norm (a : ℝ) (ha : 0 < a)
    (w : ℂ) (hw : w.re < 0) : ‖Complex.exp ((a : ℂ) * w)‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  simpa [Complex.mul_re] using mul_neg_of_pos_of_neg ha hw

private theorem entry17213_quot_ne (w : ℂ) (hw : w.re < 0)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ch17EtaQuotient w a b c ≠ 0 := by
  unfold ch17EtaQuotient
  exact div_ne_zero
    (entry17213_euler_ne _ (entry17213_exp_norm a ha w hw))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (entry17213_euler_ne _ (entry17213_exp_norm b hb w hw)))

private theorem entry17213_quot_diff (w : ℂ) (hw : w.re < 0)
    (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) :
    DifferentiableAt ℂ (fun z => ch17EtaQuotient z a b c) w := by
  have hA : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((a : ℂ) * z)) w := by
    fun_prop
  have hB : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((b : ℂ) * z)) w := by
    fun_prop
  have hC : DifferentiableAt ℂ (fun z : ℂ => Complex.exp ((c : ℂ) * z)) w := by
    fun_prop
  have h1 := (entry17213_euler_diff _ (entry17213_exp_norm a ha w hw)).comp w hA
  have h2 := (entry17213_euler_diff _ (entry17213_exp_norm b hb w hw)).comp w hB
  have hn : Complex.exp ((c : ℂ) * w) *
      eulerF (Complex.exp ((b : ℂ) * w)) ≠ 0 :=
    mul_ne_zero (Complex.exp_ne_zero _)
      (entry17213_euler_ne _ (entry17213_exp_norm b hb w hw))
  exact h1.div (hC.mul h2) hn

private theorem entry17213_euler_real (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    eulerF (q : ℂ) = (f q : ℂ) := by
  have h := RNotes.PartI.Chapter02.Euler251Products.poch_cast q q
    (by simpa [abs_of_pos hq0] using hq1)
  have hf : f q = RNotes.PartI.Chapter02.qPochR q q := by
    simpa only [f, Complex.ofReal_re] using (congrArg Complex.re h).symm
  rw [hf]
  change RNotes.qPochhammerInfinity (q : ℂ) (q : ℂ) =
    (RNotes.PartI.Chapter02.qPochR q q : ℂ)
  exact h.symm

private theorem entry17213_quot_real (x : ℝ) (hx : x < 0) (a b : ℕ)
    (ha : a ≠ 0) (hb : b ≠ 0) (c : ℝ) :
    ch17EtaQuotient (x : ℂ) (a : ℝ) (b : ℝ) c =
      ((f (Real.exp x ^ a) / (rp (Real.exp x) c * f (Real.exp x ^ b)) : ℝ) : ℂ) := by
  have hq0 : 0 < Real.exp x := Real.exp_pos _
  have hq1 : Real.exp x < 1 := Real.exp_lt_one_iff.mpr hx
  have ha0 : 0 < Real.exp x ^ a := pow_pos hq0 _
  have ha1 : Real.exp x ^ a < 1 := pow_lt_one₀ hq0.le hq1 ha
  have hb0 : 0 < Real.exp x ^ b := pow_pos hq0 _
  have hb1 : Real.exp x ^ b < 1 := pow_lt_one₀ hq0.le hq1 hb
  have he (n : ℕ) :
      Complex.exp (((n : ℝ) : ℂ) * (x : ℂ)) =
        ((Real.exp x ^ n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.exp_nat_mul]
  have hc : Complex.exp ((c : ℂ) * (x : ℂ)) = (rp (Real.exp x) c : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]
    exact congrArg (fun t : ℝ => (t : ℂ))
      ((congrArg Real.exp (mul_comm c x)).trans (Real.exp_mul x c))
  unfold ch17EtaQuotient
  rw [he a, he b, hc, entry17213_euler_real _ ha0 ha1,
    entry17213_euler_real _ hb0 hb1]
  push_cast <;> rfl

private noncomputable def entry17213_u (w : ℂ) : ℂ :=
  ch17EtaQuotient w 2 5 (3 / 24)

private noncomputable def entry17213_v (w : ℂ) : ℂ :=
  ch17EtaQuotient w 1 10 (9 / 24)

private theorem entry17213_real (x : ℝ) (hx : x < 0) :
    entry17213_u (x : ℂ) * entry17213_v (x : ℂ) -
        5 / (entry17213_u (x : ℂ) * entry17213_v (x : ℂ)) =
      (entry17213_v (x : ℂ) / entry17213_u (x : ℂ)) ^ 2 -
        (2 * entry17213_u (x : ℂ) / entry17213_v (x : ℂ)) ^ 2 := by
  let q : ℝ := Real.exp x
  let U : ℝ := set4u q 2
  let V : ℝ := set4v q 2
  have hu : entry17213_u (x : ℂ) = (U : ℂ) := by
    have hh := entry17213_quot_real x hx 2 5 (by decide) (by decide) (3 / 24)
    norm_num [entry17213_u, U, q, set4u] at hh ⊢
    exact hh
  have hv : entry17213_v (x : ℂ) = (V : ℂ) := by
    have hh := entry17213_quot_real x hx 1 10 (by decide) (by decide) (9 / 24)
    norm_num [entry17213_v, V, q, set4v] at hh ⊢
    exact hh
  have h := RNotes.PartI.Chapter17.Entry_17_2_13.entry_17_2_13 q
    ⟨Real.exp_pos x, Real.exp_lt_one_iff.mpr hx⟩
  change U * V - 5 / (U * V) =
    (V / U) ^ 2 - (2 * U / V) ^ 2 at h
  rw [hu, hv]
  have hcast := congrArg (fun t : ℝ => (t : ℂ)) h
  push_cast at hcast
  exact hcast

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open Set
open RNotes.PartI.Chapter17 (f rp set4u set4v)
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaQuotient w 2 5 (3 / 24);
    let v : ℂ := ch17EtaQuotient w 1 10 (9 / 24);
    ((u * v) - (5 / (u * v))) = (((v / u) ^ 2) - (((2 * u) / v) ^ 2)) := by
  let D : Set ℂ := {z | z.re < 0}
  let L : ℂ → ℂ := fun z =>
    entry17213_u z * entry17213_v z - 5 / (entry17213_u z * entry17213_v z)
  let R : ℂ → ℂ := fun z =>
    (entry17213_v z / entry17213_u z) ^ 2 -
      (2 * entry17213_u z / entry17213_v z) ^ 2
  have hD : IsOpen D := isOpen_lt Complex.continuous_re continuous_const
  have hDc : IsPreconnected D := (convex_halfSpace_re_lt 0).isPreconnected
  have hu (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ entry17213_u z :=
    entry17213_quot_diff z hz 2 5 (3 / 24) (by norm_num) (by norm_num)
  have hv (z : ℂ) (hz : z ∈ D) : DifferentiableAt ℂ entry17213_v z :=
    entry17213_quot_diff z hz 1 10 (9 / 24) (by norm_num) (by norm_num)
  have hu0 (z : ℂ) (hz : z ∈ D) : entry17213_u z ≠ 0 :=
    entry17213_quot_ne z hz 2 5 (3 / 24) (by norm_num) (by norm_num)
  have hv0 (z : ℂ) (hz : z ∈ D) : entry17213_v z ≠ 0 :=
    entry17213_quot_ne z hz 1 10 (9 / 24) (by norm_num) (by norm_num)
  have hL : DifferentiableOn ℂ L D := by
    intro z hz
    have hp := (hu z hz).mul (hv z hz)
    have h5 : DifferentiableAt ℂ (fun _ : ℂ => (5 : ℂ)) z := by fun_prop
    have hq := h5.div hp (mul_ne_zero (hu0 z hz) (hv0 z hz))
    exact (hp.sub hq).differentiableWithinAt
  have hR : DifferentiableOn ℂ R D := by
    intro z hz
    have h2 : DifferentiableAt ℂ (fun _ : ℂ => (2 : ℂ)) z := by fun_prop
    have hq1 := (hv z hz).div (hu z hz) (hu0 z hz)
    have hq2 := (h2.mul (hu z hz)).div (hv z hz) (hv0 z hz)
    exact ((hq1.pow 2).sub (hq2.pow 2)).differentiableWithinAt
  have hbase : (-1 : ℂ) ∈ D := by
    change (-1 : ℂ).re < 0
    norm_num
  have hcl : (-1 : ℂ) ∈ closure ({z | L z = R z} \ {(-1 : ℂ)}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let x : ℝ := -1 - ε / 2
    have hx : x < 0 := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact entry17213_real x hx
    · intro he
      have hh : (x : ℂ) = (-1 : ℂ) := Set.mem_singleton_iff.mp he
      have hh' := congrArg Complex.re hh
      simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hh'
      dsimp [x] at hh'
      linarith
    · have hsub : (-1 : ℂ) - (x : ℂ) = ((ε / 2 : ℝ) : ℂ) := by
        dsimp [x]
        push_cast <;> ring
      rw [dist_eq_norm, hsub, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      linarith
  have hall := (hL.analyticOnNhd hD).eqOn_of_preconnected_of_mem_closure
    (hR.analyticOnNhd hD) hDc hbase hcl
  exact hall (show w ∈ D from hw)

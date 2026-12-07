-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_17_2_6
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T04:14:31.232389+00:00
-- url     : https://prove2.me/submissions/228a135c-246f-4541-99a5-8e56e0c8baf0

import Definitions.hex_46.hex_65.Def_RamanujanLostNotebook_PartI_ch17_ch17EtaHalfQuotient
import Definitions.hex_1a.hex_a1.Def_RamanujanLostNotebook_PartI_ch17_ch17HalfEuler
import Definitions.hex_6b.hex_f8.Def_RNotes_PartI_Chapter17_Entry_17_2_6
import Mathlib
import Mathlib.NumberTheory.ModularForms.DedekindEta

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_17_2_6`

Title: Eta quotient identity at n=2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 17, Entry 17.2.6, p. 379, eq. (17.2.20).
Follows from: theorem `RNotes.PartI.Chapter17.Entry_17_2_6.entry_17_2_6` (module `RNotes.PartI.Chapter17.Entry_17_2_6`), which proves statement `RNotes.PartI.Chapter17.e17206` of `RNotes.PartI.Chapter17.Statements` for all real parameters. Here u = set2u q and v = set2v q 2.
Difference: variable and domain. The node is stated for complex w with Re w < 0 (q = exp w); the rnote statement is for real q with 0 < q < 1 only, i.e. real negative w = Real.log q. The node for non-real w needs an extra analytic-continuation step (both sides holomorphic in w on Re w < 0, Euler products nonvanishing there, identity theorem) that rnote does not provide.
Difference: definitions. The node's u = ch17EtaHalfQuotient w = exp (-w/10) * ch17HalfEuler (w/5) / ch17HalfEuler (5w), with ch17HalfEuler an infinite product of principal square roots exp (log (1 - exp ((k+1) w)) / 2), and v the same at 2w; rnote's set2u q = Real.sqrt (f (q^(1/5)) / (q^(1/5) * f (q^5))) and set2v q 2 the same with q^2, with f q = (qPochhammerInfinity q q).re. For real w = Real.log q they should agree (square root of a product of positive factors
equals the product of square roots, which needs multipliability); unchecked in Lean.
Difference: none in the equation itself (same polynomial identity in u and v).
-/
namespace RamanujanLostNotebook.PartI

open Set
open scoped BigOperators Topology
open RNotes.PartI.Chapter17 (f rp set2u set2v domain e17206)

private def entry1726Half : Set ℂ := {z | z.re < 0}

private lemma entry1726_scale_neg (a : ℝ) (ha : 0 < a)
    {w : ℂ} (hw : w.re < 0) : ((a : ℂ) * w).re < 0 := by
  simpa [Complex.mul_re] using mul_neg_of_pos_of_neg ha hw

private lemma entry1726_div_neg {w : ℂ} (hw : w.re < 0) :
    (w / 5).re < 0 := by
  have he : w / 5 = ((1 / 5 : ℝ) : ℂ) * w := by
    push_cast <;> ring
  rw [he]
  exact entry1726_scale_neg (1 / 5) (by norm_num) hw

private lemma entry1726_five_neg {w : ℂ} (hw : w.re < 0) :
    (5 * w).re < 0 := by
  simpa using entry1726_scale_neg 5 (by norm_num) hw

private lemma entry1726_two_neg {w : ℂ} (hw : w.re < 0) :
    (2 * w).re < 0 := by
  simpa using entry1726_scale_neg 2 (by norm_num) hw

private lemma entry1726_exp_norm {w : ℂ} (hw : w.re < 0) :
    ‖Complex.exp w‖ < 1 := by
  rw [Complex.norm_exp, Real.exp_lt_one_iff]
  exact hw

private lemma entry1726_factor_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1 - q * q ^ n ≠ 0 := by
  apply sub_ne_zero.mpr
  intro h
  have hn : ‖q * q ^ n‖ < 1 := by
    rw [← pow_succ', norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.succ_ne_zero n)
  rw [← h, norm_one] at hn
  exact (lt_irrefl (1 : ℝ)) hn

private lemma entry1726_euler_ne (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.eulerFunction q ≠ 0 := by
  change RNotes.qPochhammerInfinity q q ≠ 0
  apply RNotes.qPochhammerInfinity_ne_zero q q hq
  intro n
  exact entry1726_factor_ne q hq n

private lemma entry1726_euler_diff :
    DifferentiableOn ℂ RNotes.eulerFunction (Metric.ball (0 : ℂ) 1) := by
  have he : RNotes.eulerFunction =
      (fun q : ℂ => ∏' n : ℕ, (1 - q ^ (n + 1))) := by
    funext q
    unfold RNotes.eulerFunction RNotes.qPochhammerInfinity
    apply tprod_congr
    intro n
    rw [RNotes.qPochhammerFactor, pow_succ']
  rw [he]
  exact ModularForm.differentiableOn_tprod_one_sub_pow

/-- Squaring the convergent product removes the chosen logarithmic half powers. -/
private lemma entry1726_half_sq (w : ℂ) (hw : w.re < 0) :
    ch17HalfEuler w ^ 2 = RNotes.eulerFunction (Complex.exp w) := by
  let q : ℂ := Complex.exp w
  have hq : ‖q‖ < 1 := entry1726_exp_norm hw
  have hgeom : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hs : Summable (fun n : ℕ => -(q * q ^ n)) := by
    apply Summable.of_norm
    simpa only [norm_neg, norm_mul, norm_pow] using hgeom.mul_left ‖q‖
  have hl : Summable (fun n : ℕ => Complex.log (1 - q * q ^ n)) := by
    simpa only [sub_eq_add_neg] using Complex.summable_log_one_add_of_summable hs
  have hl2 : Summable (fun n : ℕ => Complex.log (1 - q * q ^ n) / 2) :=
    hl.div_const 2
  have hm : Multipliable
      (fun n : ℕ => Complex.exp (Complex.log (1 - q * q ^ n) / 2)) :=
    ⟨_, hl2.hasSum.cexp⟩
  have harg (n : ℕ) :
      Complex.exp (((n + 1 : ℕ) : ℂ) * w) = q * q ^ n := by
    rw [Complex.exp_nat_mul]
    change q ^ (n + 1) = q * q ^ n
    rw [pow_succ']
  have hhalf : ch17HalfEuler w =
      ∏' n : ℕ, Complex.exp (Complex.log (1 - q * q ^ n) / 2) := by
    unfold ch17HalfEuler
    apply tprod_congr
    intro n
    rw [harg n]
  change ch17HalfEuler w ^ 2 = RNotes.eulerFunction q
  rw [hhalf, pow_two, ← hm.tprod_mul hm]
  unfold RNotes.eulerFunction RNotes.qPochhammerInfinity
  apply tprod_congr
  intro n
  change Complex.exp (Complex.log (1 - q * q ^ n) / 2) *
      Complex.exp (Complex.log (1 - q * q ^ n) / 2) = 1 - q * q ^ n
  rw [← Complex.exp_add,
    show Complex.log (1 - q * q ^ n) / 2 +
      Complex.log (1 - q * q ^ n) / 2 = Complex.log (1 - q * q ^ n) by ring,
    Complex.exp_log (entry1726_factor_ne q hq n)]

private noncomputable def entry1726S (w : ℂ) : ℂ :=
  RNotes.eulerFunction (Complex.exp (w / 5)) /
    (Complex.exp (w / 5) * RNotes.eulerFunction (Complex.exp (5 * w)))

private lemma entry1726_S_ne (w : ℂ) (hw : w.re < 0) :
    entry1726S w ≠ 0 := by
  unfold entry1726S
  exact div_ne_zero
    (entry1726_euler_ne _ (entry1726_exp_norm (entry1726_div_neg hw)))
    (mul_ne_zero (Complex.exp_ne_zero _)
      (entry1726_euler_ne _ (entry1726_exp_norm (entry1726_five_neg hw))))

private lemma entry1726_eta_sq (w : ℂ) (hw : w.re < 0) :
    ch17EtaHalfQuotient w ^ 2 = entry1726S w := by
  have he : Complex.exp (-w / 10) ^ 2 = (Complex.exp (w / 5))⁻¹ := by
    rw [pow_two, ← Complex.exp_add, ← Complex.exp_neg]
    congr 1 <;> ring
  have hn := entry1726_euler_ne (Complex.exp (5 * w))
    (entry1726_exp_norm (entry1726_five_neg hw))
  unfold ch17EtaHalfQuotient entry1726S
  rw [div_pow, mul_pow, he,
    entry1726_half_sq (w / 5) (entry1726_div_neg hw),
    entry1726_half_sq (5 * w) (entry1726_five_neg hw)]
  field_simp [Complex.exp_ne_zero (w / 5), hn] <;> ring

private lemma entry1726_S_diff : DifferentiableOn ℂ entry1726S entry1726Half := by
  have ha : DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp (z / 5)) entry1726Half := by
    fun_prop
  have hb : DifferentiableOn ℂ
      (fun z : ℂ => Complex.exp (5 * z)) entry1726Half := by
    fun_prop
  have hA : DifferentiableOn ℂ
      (fun z : ℂ => RNotes.eulerFunction (Complex.exp (z / 5))) entry1726Half := by
    apply entry1726_euler_diff.comp ha
    intro z hz
    change Complex.exp (z / 5) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    exact entry1726_exp_norm (entry1726_div_neg (show z.re < 0 from hz))
  have hB : DifferentiableOn ℂ
      (fun z : ℂ => RNotes.eulerFunction (Complex.exp (5 * z))) entry1726Half := by
    apply entry1726_euler_diff.comp hb
    intro z hz
    change Complex.exp (5 * z) ∈ Metric.ball (0 : ℂ) 1
    rw [Metric.mem_ball, dist_zero_right]
    exact entry1726_exp_norm (entry1726_five_neg (show z.re < 0 from hz))
  exact hA.div (ha.mul hB) (fun z hz =>
    mul_ne_zero (Complex.exp_ne_zero _)
      (entry1726_euler_ne _
        (entry1726_exp_norm (entry1726_five_neg (show z.re < 0 from hz)))))

private lemma entry1726_f_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    f q = RNotes.PartI.Chapter02.T2Analytic.E q := by
  have h := congrArg Complex.re
    (RNotes.PartI.Chapter02.T2Analytic.E_cast q hq0 hq1)
  simpa only [Complex.ofReal_re, RNotes.eulerFunction, f] using h.symm

private lemma entry1726_f_cast (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (f q : ℂ) = RNotes.eulerFunction (q : ℂ) := by
  rw [entry1726_f_eq q hq0 hq1]
  exact RNotes.PartI.Chapter02.T2Analytic.E_cast q hq0 hq1

private lemma entry1726_f_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < f q := by
  rw [entry1726_f_eq q hq0 hq1]
  exact RNotes.PartI.Chapter02.T2Analytic.E_pos q hq0 hq1

private lemma entry1726_S_real (x : ℝ) (hx : x < 0) (n : ℕ) (hn : n ≠ 0) :
    entry1726S ((n : ℂ) * (x : ℂ)) =
      (((set2v (Real.exp x) n)^2 : ℝ) : ℂ) := by
  let q : ℝ := Real.exp x
  let t : ℝ := q ^ ((n : ℝ) / 5)
  let s : ℝ := q ^ (5 * n)
  have hq0 : 0 < q := Real.exp_pos x
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr hx
  have hn0 : 0 < n := Nat.pos_of_ne_zero hn
  have ht0 : 0 < t := Real.rpow_pos_of_pos hq0 _
  have ht1 : t < 1 := Real.rpow_lt_one hq0.le hq1 (by positivity)
  have hs0 : 0 < s := pow_pos hq0 _
  have hs1 : s < 1 := pow_lt_one₀ hq0.le hq1 (by positivity)
  have hA : Complex.exp ((n : ℂ) * (x : ℂ) / 5) = (t : ℂ) := by
    have ht : t = Real.exp (x * ((n : ℝ) / 5)) := by
      change (Real.exp x) ^ ((n : ℝ) / 5) = _
      rw [Real.rpow_def_of_pos (Real.exp_pos x), Real.log_exp]
    rw [ht, Complex.ofReal_exp]
    push_cast <;> congr 1 <;> ring
  have hB : Complex.exp (5 * ((n : ℂ) * (x : ℂ))) = (s : ℂ) := by
    change Complex.exp (5 * ((n : ℂ) * (x : ℂ))) =
      ((Real.exp x ^ (5 * n) : ℝ) : ℂ)
    rw [Complex.ofReal_pow, Complex.ofReal_exp, ← Complex.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have hsq : (set2v q n)^2 = f t / (t * f s) := by
    change (Real.sqrt (f t / (t * f s)))^2 = _
    exact Real.sq_sqrt (div_pos (entry1726_f_pos t ht0 ht1)
      (mul_pos ht0 (entry1726_f_pos s hs0 hs1))).le
  change entry1726S ((n : ℂ) * (x : ℂ)) = (((set2v q n)^2 : ℝ) : ℂ)
  unfold entry1726S
  rw [hA, hB, ← entry1726_f_cast t ht0 ht1, ← entry1726_f_cast s hs0 hs1,
    hsq, Complex.ofReal_div, Complex.ofReal_mul]

private def entry1726Poly {K : Type*} [CommRing K] (a b : K) : K :=
  a^3 + b^3 - a^2*b^2 - 5*a*b - 2*a^2*b - 2*a*b^2

private lemma entry1726_clear {K : Type*} [Field K] (u v : K)
    (hu : u ≠ 0) (hv : v ≠ 0) :
    (u*v + 5/(u*v) - ((u/v)^3 + (v/u)^3 - 2*(u/v + v/u))) *
      (u^3*v^3) = -entry1726Poly (u^2) (v^2) := by
  unfold entry1726Poly
  field_simp [hu, hv] <;> ring

private lemma entry1726_poly_real (x : ℝ) (hx : x < 0) :
    entry1726Poly (entry1726S (x : ℂ)) (entry1726S (2 * (x : ℂ))) = 0 := by
  let q : ℝ := Real.exp x
  let u : ℝ := set2u q
  let v : ℝ := set2v q 2
  have hU : entry1726S (x : ℂ) = ((u^2 : ℝ) : ℂ) := by
    simpa [u, q, set2v, set2u] using entry1726_S_real x hx 1 (by decide)
  have hV : entry1726S (2 * (x : ℂ)) = ((v^2 : ℝ) : ℂ) := by
    simpa [v, q] using entry1726_S_real x hx 2 (by decide)
  have hu : u ≠ 0 := by
    intro h
    apply entry1726_S_ne (x : ℂ) (by simpa using hx)
    rw [hU, h]
    norm_num
  have hv : v ≠ 0 := by
    intro h
    apply entry1726_S_ne (2 * (x : ℂ))
      (entry1726_two_neg (by simpa using hx))
    rw [hV, h]
    norm_num
  have h := RNotes.PartI.Chapter17.Entry_17_2_6.entry_17_2_6 q
  unfold e17206 at h
  have hr := h (show domain q from ⟨Real.exp_pos x, Real.exp_lt_one_iff.mpr hx⟩)
  change u*v + 5/(u*v) = (u/v)^3 + (v/u)^3 - 2*(u/v + v/u) at hr
  have he := entry1726_clear u v hu hv
  rw [hr, sub_self, zero_mul] at he
  have hp : entry1726Poly (u^2) (v^2) = 0 := by
    simpa using he.symm
  rw [hU, hV]
  unfold entry1726Poly at hp ⊢
  first
  | exact_mod_cast hp
  | have hc := congrArg (fun t : ℝ => (t : ℂ)) hp
    push_cast at hc
    exact hc

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Set
open scoped BigOperators Topology
open RNotes.PartI.Chapter17 (f rp set2u set2v domain e17206)
theorem solution (w : ℂ) (hw : w.re < 0) :
    let u : ℂ := ch17EtaHalfQuotient w;
    let v : ℂ := ch17EtaHalfQuotient (2 * w);
    ((u * v) + (5 / (u * v))) = ((((u / v) ^ 3) + ((v / u) ^ 3)) - (2 * ((u / v) + (v / u)))) := by
  let U : ℂ → ℂ := entry1726S
  let V : ℂ → ℂ := fun z => entry1726S (2 * z)
  let P : ℂ → ℂ := fun z => entry1726Poly (U z) (V z)
  have hU : DifferentiableOn ℂ U entry1726Half := entry1726_S_diff
  have hV : DifferentiableOn ℂ V entry1726Half := by
    apply entry1726_S_diff.comp
      (show DifferentiableOn ℂ (fun z : ℂ => 2 * z) entry1726Half by fun_prop)
    intro z hz
    exact entry1726_two_neg (show z.re < 0 from hz)
  have h5 : DifferentiableOn ℂ (fun _ : ℂ => (5 : ℂ)) entry1726Half := by
    fun_prop
  have h2 : DifferentiableOn ℂ (fun _ : ℂ => (2 : ℂ)) entry1726Half := by
    fun_prop
  have hP : DifferentiableOn ℂ P entry1726Half := by
    change DifferentiableOn ℂ
      (fun z => entry1726Poly (U z) (V z)) entry1726Half
    unfold entry1726Poly
    exact (((((hU.pow 3).add (hV.pow 3)).sub ((hU.pow 2).mul (hV.pow 2))).sub
      ((h5.mul hU).mul hV)).sub ((h2.mul (hU.pow 2)).mul hV)).sub
      ((h2.mul hU).mul (hV.pow 2))
  have hzero : DifferentiableOn ℂ (fun _ : ℂ => (0 : ℂ)) entry1726Half := by
    fun_prop
  have hopen : IsOpen entry1726Half :=
    isOpen_lt Complex.continuous_re continuous_const
  have hconn : IsPreconnected entry1726Half :=
    (convex_halfSpace_re_lt 0).isPreconnected
  let z₀ : ℂ := ((-1 : ℝ) : ℂ)
  have hz₀ : z₀ ∈ entry1726Half := by
    change ((-1 : ℝ) : ℂ).re < 0
    norm_num
  have hacc : z₀ ∈ closure ({z : ℂ | P z = 0} \ {z₀}) := by
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    let x : ℝ := -1 - ε / 2
    have hx : x < 0 := by dsimp [x]; linarith
    refine ⟨(x : ℂ), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · exact entry1726_poly_real x hx
      · change (x : ℂ) ≠ z₀
        intro h
        have heq : x = -1 := by
          simpa [z₀] using congrArg Complex.re h
        dsimp [x] at heq
        linarith
    · change dist ((-1 : ℝ) : ℂ) (x : ℂ) < ε
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      change |(-1 : ℝ) - (-1 - ε / 2)| < ε
      rw [abs_of_nonneg (show 0 ≤ (-1 : ℝ) - (-1 - ε / 2) by linarith)]
      linarith
  have heq : EqOn P (fun _ : ℂ => (0 : ℂ)) entry1726Half :=
    (hP.analyticOnNhd hopen).eqOn_of_preconnected_of_frequently_eq
      (hzero.analyticOnNhd hopen) hconn hz₀
      (mem_closure_ne_iff_frequently_within.mp hacc)
  have hpoly : entry1726Poly (entry1726S w) (entry1726S (2 * w)) = 0 :=
    heq (show w ∈ entry1726Half from hw)
  let u : ℂ := ch17EtaHalfQuotient w
  let v : ℂ := ch17EtaHalfQuotient (2 * w)
  have hu2 : u^2 = entry1726S w := entry1726_eta_sq w hw
  have hv2 : v^2 = entry1726S (2 * w) :=
    entry1726_eta_sq (2 * w) (entry1726_two_neg hw)
  have hu : u ≠ 0 := by
    intro h
    apply entry1726_S_ne w hw
    rw [← hu2, h]
    norm_num
  have hv : v ≠ 0 := by
    intro h
    apply entry1726_S_ne (2 * w) (entry1726_two_neg hw)
    rw [← hv2, h]
    norm_num
  have hc := entry1726_clear u v hu hv
  rw [hu2, hv2, hpoly, neg_zero] at hc
  change u*v + 5/(u*v) = (u/v)^3 + (v/u)^3 - 2*(u/v + v/u)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right
    (mul_ne_zero (pow_ne_zero _ hu) (pow_ne_zero _ hv)))

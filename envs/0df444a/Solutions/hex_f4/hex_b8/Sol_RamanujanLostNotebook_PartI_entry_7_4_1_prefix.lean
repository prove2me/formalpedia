-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_7_4_1_prefix
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:23:55.377518+00:00
-- url     : https://prove2.me/submissions/ae44c114-386f-4322-8240-04125612d606

import Definitions.hex_bb.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07CFConverges
import Definitions.hex_e9.hex_fd.Def_RamanujanLostNotebook_PartI_ch07_ch07Continuants
import Definitions.hex_93.hex_27.Def_RamanujanLostNotebook_PartI_ch07_ch07Convergent
import Definitions.hex_5d.hex_0b.Def_RamanujanLostNotebook_PartI_ch07_ch07Leading
import Definitions.hex_52.hex_a7.Def_RamanujanLostNotebook_PartI_ch07_ch07RLog
import Definitions.hex_79.hex_d2.Def_RamanujanLostNotebook_PartI_ch07_ch07RPrefix
import Definitions.hex_48.hex_b5.Def_RamanujanLostNotebook_PartI_ch07_ch07RR
import Definitions.hex_c8.hex_84.Def_RamanujanLostNotebook_PartI_ch07_ch07RRNumerator
import Definitions.hex_ae.hex_f6.Def_RNotes_PartI_Chapter07_Entry_7_4_1
import Definitions.hex_06.hex_28.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Proof
import Definitions.hex_9e.hex_56.Def_RNotes_PartI_Chapter07_Entry_7_4_1_Lemmas
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_7_4_1_prefix`

Title: Generalized Rogers–Ramanujan cubic exponent.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 7, Entry 7.4.1, p. 193, eq. (7.4.1).
Follows from: `RNotes.PartI.Chapter07.Entry_7_4_1_Proof.entry_7_4_1_cubic` (for a > 0: `(fun x => R a x - cubicApprox a x) =o[atZeroPos] (fun x => x ^ 3)`, in module `RNotes.PartI.Chapter07.Entry_7_4_1_Proof`, which this stub does not import yet), with convergence from `RNotes.PartI.Chapter07.Entry_7_4_1_Components.R_converges` (a > 0, x > 0) and the tail bound `RNotes.PartI.Chapter07.Entry_7_4_1_Components.tail_ge_one` (a > 0). The definitions `R`, `cubicApprox`,
`leadingFactor`, `exponentPrefix`, `atZeroPos` are in namespace `RNotes.PartI.Chapter07.Entry_7_4_1`. rnote has no Statements.lean def for this entry.
Difference: domain: platform a > -1/4, rnote a > 0 only. The case a = 0 is trivial (R = 1, leading factor 1, prefix 0); the range -1/4 < a < 0 (negative partial numerators) is not covered by rnote.
Difference: platform states the expansion for the logarithm, `ch07RLog a x - ch07RPrefix a x = o(x^3)` with `ch07RLog a x = log (ch07RR a x / ch07Leading a)`; rnote states it for the value, `R a x - leadingFactor a * exp (exponentPrefix a x) = o(x^3)`. Passing from rnote's form needs leadingFactor a > 0 and exp(prefix) tending to 1, so that log is Lipschitz near the limit.
Difference: `ch07RPrefix` and `exponentPrefix` are the same formula; `ch07Leading` and `leadingFactor` are the same formula 2/(1 + √(1+4a)).
Difference: continued fraction: platform `ch07RR a x` is the limUnder of real parts of forward-continuant convergents with numerators `ch07RRNumerator a x n = a e^(-nx)` and denominators 1; rnote `R a x` is the limUnder of `1 / tail a x n 0` with backward tails `1 + a e^(-(k+1)x) / tail`; agreement of the finite approximants is unchecked.
Difference: platform asserts `0 < ch07RR a x` and `ch07CFConverges` (eventual nonzero continuant denominators and convergence of the complex convergents) for every x > 0; rnote gives only existence of the limit (`R_converges`) and tail ≥ 1. Positivity of R follows from tail ≤ 1 + a but is not a public rnote theorem (the bound `R_mem_Icc_zero_one` is private).
-/
open Filter Asymptotics
namespace RamanujanLostNotebook.PartI

open scoped Topology
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components

private noncomputable def p741shift (a x : ℝ) : ℝ := a * Real.exp (-x)

private lemma p741shift_mem {a b x : ℝ} (hab : a ≤ b) (hb : b ≤ 0)
    (hx : 0 ≤ x) : p741shift b x ∈ Set.Icc a 0 := by
  have hq : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq0 := (Real.exp_pos (-x)).le
  unfold p741shift
  exact ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr hb) (sub_nonneg.mpr hq)],
    mul_nonpos_of_nonpos_of_nonneg hb hq0⟩

private noncomputable def p741approx (a x : ℝ) (n : ℕ) : ℝ :=
  1 / tail a x n 0

private lemma p741approx_succ (a x : ℝ) (n : ℕ) :
    p741approx a x (n + 1) =
      1 / (1 + p741shift a x * p741approx (p741shift a x) x n) := by
  unfold p741approx
  rw [tail_recurrence, tail_shift_param]
  simp [p741shift, div_eq_mul_inv]

private lemma p741den_bounds {a y : ℝ} (ha : -1 / 4 < a) (ha0 : a ≤ 0)
    (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    1 / 2 < 1 + a * y ∧ 1 + a * y ≤ 1 := by
  exact ⟨by nlinarith [mul_nonneg (neg_nonneg.mpr ha0) (sub_nonneg.mpr hy.2)],
    by nlinarith [mul_nonpos_of_nonpos_of_nonneg ha0 hy.1]⟩

private lemma p741approx_neg_bounds (x : ℝ) (hx : 0 ≤ x) :
    ∀ (n : ℕ) (a : ℝ), -1 / 4 < a → a ≤ 0 →
      p741approx a x n ∈ Set.Icc (1 : ℝ) 2 := by
  intro n
  induction n with
  | zero =>
      intro a ha ha0
      simp [p741approx, tail]
  | succ n ih =>
      intro a ha ha0
      have hs := p741shift_mem (le_refl a) ha0 hx
      have ht := ih (p741shift a x) (ha.trans_le hs.1) hs.2
      have hd := p741den_bounds (ha.trans_le hs.1) hs.2
        (show p741approx (p741shift a x) x n ∈ Set.Icc (0 : ℝ) 2 from
          ⟨by linarith [ht.1], ht.2⟩)
      rw [p741approx_succ]
      have hp : 0 < 1 + p741shift a x * p741approx (p741shift a x) x n := by
        linarith [hd.1]
      exact ⟨(le_div_iff₀ hp).2 (by linarith [hd.2]),
        (div_le_iff₀ hp).2 (by linarith [hd.1])⟩

private lemma p741approx_neg_mono (x : ℝ) (hx : 0 ≤ x) :
    ∀ (n : ℕ) (a : ℝ), -1 / 4 < a → a ≤ 0 →
      p741approx a x n ≤ p741approx a x (n + 1) := by
  intro n
  induction n with
  | zero =>
      intro a ha ha0
      simpa [p741approx, tail] using (p741approx_neg_bounds x hx 1 a ha ha0).1
  | succ n ih =>
      intro a ha ha0
      have hs := p741shift_mem (le_refl a) ha0 hx
      have hb := ha.trans_le hs.1
      have ht := p741approx_neg_bounds x hx (n + 1) _ hb hs.2
      have hd := p741den_bounds hb hs.2
        (show p741approx (p741shift a x) x (n + 1) ∈ Set.Icc (0 : ℝ) 2 from
          ⟨by linarith [ht.1], ht.2⟩)
      rw [p741approx_succ a x n, p741approx_succ a x (n + 1)]
      apply one_div_le_one_div_of_le (by linarith [hd.1])
      have hle := mul_le_mul_of_nonpos_left (ih _ hb hs.2) hs.2
      linarith only [hle]

private lemma p741tendsto (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    Tendsto (p741approx a x) atTop (nhds (R a x)) := by
  by_cases hp : 0 < a
  · obtain ⟨v, hv⟩ := R_converges a x hp hx
    have he : R a x = v := hv.limUnder_eq
    rw [he]
    exact hv
  · have hm : Monotone (p741approx a x) :=
      monotone_nat_of_le_succ fun n => p741approx_neg_mono x hx.le n a ha (le_of_not_gt hp)
    have hbounded : BddAbove (Set.range (p741approx a x)) :=
      ⟨2, by rintro _ ⟨n, rfl⟩; exact (p741approx_neg_bounds x hx.le n a ha (le_of_not_gt hp)).2⟩
    have ht := tendsto_atTop_ciSup hm hbounded
    have he : R a x = ⨆ n, p741approx a x n := ht.limUnder_eq
    rwa [he]

private lemma p741R_neg_bounds (a x : ℝ) (ha : -1 / 4 < a) (ha0 : a ≤ 0)
    (hx : 0 < x) : R a x ∈ Set.Icc (1 : ℝ) 2 := by
  have ht := p741tendsto a x ha hx
  exact ⟨ge_of_tendsto' ht (fun n => (p741approx_neg_bounds x hx.le n a ha ha0).1),
    le_of_tendsto' ht (fun n => (p741approx_neg_bounds x hx.le n a ha ha0).2)⟩

private lemma p741R_pos (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    0 < R a x := by
  by_cases hp : 0 < a
  · have ht := p741tendsto a x ha hx
    have hl : 1 / (1 + a * Real.exp (-x)) ≤ R a x :=
      ge_of_tendsto' ht fun n =>
        (RNotes.PartI.Chapter07.Entry_7_4_1_Lemmas.approx741_bounds a x hp n).1
    exact lt_of_lt_of_le (by positivity) hl
  · linarith [(p741R_neg_bounds a x ha (le_of_not_gt hp) hx).1]

private lemma p741R_eq (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    R a x = 1 / (1 + p741shift a x * R (p741shift a x) x) := by
  by_cases hp : 0 < a
  · exact R_functional_equation a x hp hx (R_converges a x hp hx)
      (R_converges (p741shift a x) x (mul_pos hp (Real.exp_pos _)) hx)
  · have hs := p741shift_mem (le_refl a) (le_of_not_gt hp) hx.le
    have hb := ha.trans_le hs.1
    have hr := p741R_neg_bounds (p741shift a x) x hb hs.2 hx
    have hd := p741den_bounds hb hs.2
      (show R (p741shift a x) x ∈ Set.Icc (0 : ℝ) 2 from
        ⟨by linarith [hr.1], hr.2⟩)
    have ht : Tendsto (fun n => p741approx a x (n + 1)) atTop (nhds (R a x)) :=
      (p741tendsto a x ha hx).comp (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun n => 1 / (1 + p741shift a x * p741approx (p741shift a x) x n))
        atTop (nhds (1 / (1 + p741shift a x * R (p741shift a x) x))) :=
      tendsto_const_nhds.div ((tendsto_const_nhds (x := (1 : ℝ))).add
        ((p741tendsto _ x hb hx).const_mul (p741shift a x))) (by linarith [hd.1])
    exact tendsto_nhds_unique ht (ht'.congr fun n => (p741approx_succ a x n).symm)

-- Real continuants, including both empty and singleton intervals.
private noncomputable def p741K (u : ℕ → ℝ) (k : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | n + 2 => p741K u k (n + 1) + u (k + n + 1) * p741K u k n

private lemma p741K_step (u : ℕ → ℝ) (k n : ℕ) :
    p741K u k (n + 2) = p741K u k (n + 1) + u (k + n + 1) * p741K u k n := rfl

private lemma p741K_back (u : ℕ → ℝ) : ∀ n k : ℕ,
    p741K u k (n + 2) = p741K u (k + 1) (n + 1) + u (k + 1) * p741K u (k + 2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro k
      match n with
      | 0 => simp [p741K]
      | 1 =>
          rw [p741K_step u k 1, p741K_step u k 0, p741K_step u (k+1) 0]
          simp only [p741K, mul_one, Nat.add_zero]
          rw [show k+1+1=k+2 by omega]
          ring
      | m+2 =>
          rw [p741K_step u k (m+2)]
          rw [show m+2+1=(m+1)+2 by omega, ih (m+1) (by omega) k, ih m (by omega) k]
          rw [p741K_step u (k+1) (m+1), p741K_step u (k+2) m]
          rw [show (k+1)+(m+1)+1=k+(m+2)+1 by omega,
            show (k+2)+m+1=k+(m+2)+1 by omega]
          ring

private lemma p741K_pos_pair (u : ℕ → ℝ) (hu : ∀ n, -1/4 ≤ u n) (k : ℕ) :
    ∀ n, 0 < p741K u k n ∧ 0 < p741K u k (n+1) ∧
      p741K u k n ≤ 2 * p741K u k (n+1) := by
  intro n
  induction n with
  | zero => norm_num [p741K]
  | succ n ih =>
      rw [show n.succ + 1 = n + 2 by omega, p741K_step]
      have hm := mul_nonneg (show 0 ≤ u (k+n+1) + 1/4 by linarith [hu (k+n+1)]) ih.1.le
      refine ⟨ih.2.1, ?_, ?_⟩ <;> nlinarith [ih.2.2, ih.2.1]

private noncomputable def p741u (a x : ℝ) (n : ℕ) : ℝ :=
  a * Real.exp (-(n : ℝ) * x)

private lemma p741u_lower (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    ∀ n, -1/4 ≤ p741u a x n := by
  intro n
  have he := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n : (0 : ℝ) ≤ n)) hx.le)
  have hp := (Real.exp_pos (-(n : ℝ) * x)).le
  unfold p741u
  by_cases h : 0 ≤ a
  · linarith [mul_nonneg h hp]
  · have hm := mul_nonneg (neg_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr he)
    nlinarith

private lemma p741tail_K (a x : ℝ) (ha : -1 / 4 < a) (hx : 0 < x) :
    ∀ n k, tail a x n k =
      p741K (p741u a x) k (n+1) / p741K (p741u a x) (k+1) n := by
  have hk (k n : ℕ) : p741K (p741u a x) k n ≠ 0 :=
    (p741K_pos_pair _ (p741u_lower a x ha hx) k n).1.ne'
  intro n
  induction n with
  | zero => intro k; simp [tail, p741K]
  | succ n ih =>
      intro k
      rw [tail_recurrence, ih (k+1)]
      rw [show n.succ + 1 = n + 2 by omega, p741K_back]
      change 1 + p741u a x (k+1) /
        (p741K (p741u a x) (k+1) (n+1) / p741K (p741u a x) (k+2) n) = _
      field_simp [hk] <;> ring

private lemma p741continuants (a x : ℝ) : ∀ n,
    ch07Continuants (ch07RRNumerator a x) (fun _ => 1) n =
      ((p741K (p741u a x) 1 n : ℂ), (p741K (p741u a x) 0 (n+1) : ℂ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      match n with
      | 0 => simp [ch07Continuants, p741K]
      | 1 => simp [ch07Continuants, ch07RRNumerator, p741K, p741u, add_comm]
      | m+2 =>
          rw [ch07Continuants, ih (m+1) (by omega), ih m (by omega)]
          simp only [Prod.fst, Prod.snd, one_mul]
          rw [p741K_step (p741u a x) 1 m,
            show m+2+1 = (m+1)+2 by omega, p741K_step (p741u a x) 0 (m+1)]
          rw [show 1+m+1 = m+2 by omega, show 0+(m+1)+1 = m+2 by omega]
          simp only [ch07RRNumerator, p741u, Complex.ofReal_add, Complex.ofReal_mul]

private lemma p741bridge (a x : ℝ) (ha : -1/4 < a) (hx : 0 < x) :
    ch07RR a x = R a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((R a x : ℝ) : ℂ) := by
  have hk (k n : ℕ) : p741K (p741u a x) k n ≠ 0 :=
    (p741K_pos_pair _ (p741u_lower a x ha hx) k n).1.ne'
  have he (n : ℕ) : ch07Convergent (ch07RRNumerator a x) (fun _ => 1) n =
      (p741approx a x n : ℂ) := by
    rw [ch07Convergent, p741continuants, p741approx, p741tail_K a x ha hx]
    push_cast
    simp [div_eq_mul_inv, mul_comm]
  have ht := p741tendsto a x ha hx
  have htC : Tendsto (ch07Convergent (ch07RRNumerator a x) (fun _ => 1)) atTop
      (nhds ((R a x : ℝ) : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto _).comp ht).congr fun n => (he n).symm
  constructor
  · unfold ch07RR
    exact ((Complex.continuous_re.tendsto _).comp htC).limUnder_eq.trans (Complex.ofReal_re _)
  · exact ⟨Eventually.of_forall (fun n => by
      rw [p741continuants]
      change (↑(p741K (p741u a x) 0 (n+1)) : ℂ) ≠ 0
      exact_mod_cast hk 0 (n+1)), htC⟩

private lemma p741leading_pos (b : ℝ) : 0 < leadingFactor b := by
  unfold leadingFactor
  positivity

private lemma p741A_pos (b x : ℝ) : 0 < cubicApprox b x :=
  mul_pos (p741leading_pos b) (Real.exp_pos _)

private lemma p741A_zero (b : ℝ) : cubicApprox b 0 = leadingFactor b := by
  simp [cubicApprox, exponentPrefix]

-- Use a log/exp presentation to certify analyticity of the square-root
-- and fractional powers only where their base is strictly positive.
private lemma p741A_analytic (b t : ℝ) (hb : -1/4 < b) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => cubicApprox z.1 z.2) (b,t) := by
  let g : ℝ × ℝ → ℝ := fun z =>
    (2 / (1 + Real.exp (Real.log (1 + 4*z.1) * (1/2 : ℝ)))) *
    Real.exp (z.1*z.2/(1+4*z.1) -
      z.1*(1-z.1)*z.2^2/(2*Real.exp (Real.log (1+4*z.1)*(5/2 : ℝ))) +
      z.1*(1-z.1)*(1-14*z.1)*z.2^3/(6*(1+4*z.1)^4))
  have hbase : 0 < 1+4*b := by linarith
  have hF : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) (b,t) := analyticAt_fst
  have hT : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) (b,t) := analyticAt_snd
  have hbaseA : AnalyticAt ℝ (fun z : ℝ × ℝ => 1+4*z.1) (b,t) :=
    (analyticAt_const (v := (1 : ℝ))).add ((analyticAt_const (v := (4 : ℝ))).mul hF)
  have hlog : AnalyticAt ℝ (fun z : ℝ × ℝ => Real.log (1+4*z.1)) (b,t) := by
    exact AnalyticAt.comp (f := fun z : ℝ × ℝ => 1+4*z.1)
      (x := (b,t)) (analyticAt_log hbase) hbaseA
  have hsqrt : AnalyticAt ℝ
      (fun z : ℝ × ℝ => Real.exp (Real.log (1+4*z.1)*(1/2 : ℝ))) (b,t) :=
    (hlog.mul (analyticAt_const (v := (1/2 : ℝ)))).rexp'
  have hlead : AnalyticAt ℝ
      (fun z : ℝ × ℝ => 2/(1+Real.exp (Real.log (1+4*z.1)*(1/2 : ℝ)))) (b,t) :=
    (analyticAt_const (v := (2 : ℝ))).div
      ((analyticAt_const (v := (1 : ℝ))).add hsqrt) (by positivity)
  have hone : AnalyticAt ℝ (fun z : ℝ × ℝ => 1-z.1) (b,t) :=
    (analyticAt_const (v := (1 : ℝ))).sub hF
  have hfourteen : AnalyticAt ℝ (fun z : ℝ × ℝ => 1-14*z.1) (b,t) :=
    (analyticAt_const (v := (1 : ℝ))).sub ((analyticAt_const (v := (14 : ℝ))).mul hF)
  have hden2 : AnalyticAt ℝ
      (fun z : ℝ × ℝ => 2*Real.exp (Real.log (1+4*z.1)*(5/2 : ℝ))) (b,t) :=
    (analyticAt_const (v := (2 : ℝ))).mul
      ((hlog.mul (analyticAt_const (v := (5/2 : ℝ)))).rexp')
  have hden3 : AnalyticAt ℝ (fun z : ℝ × ℝ => 6*(1+4*z.1)^4) (b,t) :=
    (analyticAt_const (v := (6 : ℝ))).mul (hbaseA.pow 4)
  have hterm1 : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1*z.2/(1+4*z.1)) (b,t) :=
    (hF.mul hT).div hbaseA hbase.ne'
  have hterm2 : AnalyticAt ℝ
      (fun z : ℝ × ℝ => z.1*(1-z.1)*z.2^2/
        (2*Real.exp (Real.log (1+4*z.1)*(5/2 : ℝ)))) (b,t) :=
    ((hF.mul hone).mul (hT.pow 2)).div hden2 (by positivity)
  have hterm3 : AnalyticAt ℝ
      (fun z : ℝ × ℝ => z.1*(1-z.1)*(1-14*z.1)*z.2^3/
        (6*(1+4*z.1)^4)) (b,t) :=
    (((hF.mul hone).mul hfourteen).mul (hT.pow 3)).div hden3
      (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 6) (pow_pos hbase 4)))
  have hg : AnalyticAt ℝ g (b,t) := by
    dsimp [g]
    exact hlead.mul (((hterm1.sub hterm2).add hterm3).rexp')
  apply hg.congr
  have hev : ∀ᶠ z : ℝ × ℝ in nhds (b,t), 0 < 1+4*z.1 :=
    (show ContinuousAt (fun z : ℝ × ℝ => 1+4*z.1) (b,t) by fun_prop).tendsto.eventually
      (eventually_gt_nhds hbase)
  filter_upwards [hev] with z hz
  dsimp [g, cubicApprox, leadingFactor, exponentPrefix]
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hz]

private lemma p741A_limit (b : ℝ) (hb : -1/4 < b) :
    Tendsto (cubicApprox b) atZeroPos (nhds (leadingFactor b)) := by
  have h : ContinuousAt (fun x : ℝ => cubicApprox b x) 0 :=
    (p741A_analytic b 0 hb).along_snd.continuousAt
  rw [← p741A_zero b]
  exact h.tendsto.mono_left nhdsWithin_le_nhds

private lemma p741A_shift_limit (b : ℝ) (hb : -1/4 < b) :
    Tendsto (fun x => cubicApprox (p741shift b x) x) atZeroPos (nhds (leadingFactor b)) := by
  have hs : Tendsto (fun x : ℝ => (p741shift b x,x)) (nhds 0) (nhds (b,0)) := by
    have hc : ContinuousAt (fun x : ℝ => (p741shift b x,x)) 0 := by unfold p741shift; fun_prop
    simpa [p741shift] using hc.tendsto
  rw [← p741A_zero b]
  exact ((p741A_analytic b 0 hb).continuousAt.tendsto.comp hs).mono_left nhdsWithin_le_nhds

private noncomputable def p741D (z : ℝ × ℝ) : ℝ :=
  cubicApprox z.1 z.2 * (1 + p741shift z.1 z.2 * cubicApprox (p741shift z.1 z.2) z.2) - 1

private lemma p741D_pos_order (b : ℝ) (hb : 0 < b) :
    (fun x : ℝ => p741D (b,x)) =O[atZeroPos] (fun x : ℝ => x^4) := by
  have hb' : -1/4 < b := by linarith
  have h := cubic_defect_O_x4 b hb
  have hs := stability_contraction b hb h
  have hB : Tendsto (p741shift b) atZeroPos (nhds b) := by
    have hc : ContinuousAt (p741shift b) 0 := by unfold p741shift; fun_prop
    have ht := hc.tendsto.mono_left (show atZeroPos ≤ nhds 0 from nhdsWithin_le_nhds)
    simpa [p741shift] using ht
  have h4 : Tendsto (fun x : ℝ => x^4) atZeroPos (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => x^4) 0 := by fun_prop
    simpa using hc.tendsto.mono_left
      (show atZeroPos ≤ nhds (0 : ℝ) from nhdsWithin_le_nhds)
  have hE := h.trans_tendsto h4
  have hR : Tendsto (R b) atZeroPos (nhds (leadingFactor b)) := by
    simpa only [Pi.add_apply, zero_add, sub_add_cancel] using hE.add (p741A_limit b hb')
  have hF : (fun x => 1 + p741shift b x * cubicApprox (p741shift b x) x)
      =O[atZeroPos] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto (tendsto_const_nhds.add (hB.mul (p741A_shift_limit b hb'))) one_ne_zero
  have hG : (fun x => R b x * p741shift b x) =O[atZeroPos] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto (hR.mul hB) one_ne_zero
  have h1 : (fun x => -(R b x - cubicApprox b x) *
      (1 + p741shift b x * cubicApprox (p741shift b x) x))
      =O[atZeroPos] (fun x : ℝ => x^4) := by
    simpa only [mul_one] using h.neg_left.mul hF
  have h2 : (fun x => (R b x * p741shift b x) *
      -(R (p741shift b x) x - cubicApprox (p741shift b x) x))
      =O[atZeroPos] (fun x : ℝ => x^4) := by
    simpa only [one_mul, p741shift] using hG.mul hs.neg_left
  have hsum : (fun x =>
      -(R b x - cubicApprox b x) * (1 + p741shift b x * cubicApprox (p741shift b x) x) +
      (R b x * p741shift b x) * -(R (p741shift b x) x - cubicApprox (p741shift b x) x))
      =O[atZeroPos] (fun x : ℝ => x^4) :=
    h1.add h2
  apply hsum.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hR' := p741R_eq b x hb' hx'
    have hp : 0 < 1 + p741shift b x * R (p741shift b x) x := by
      have hsp : 0 < p741shift b x := mul_pos hb (Real.exp_pos _)
      have hbs : -1/4 < p741shift b x := by linarith
      have hrp := p741R_pos _ x hbs hx'
      linarith [mul_pos hsp hrp]
    have he : R b x * (1 + p741shift b x * R (p741shift b x) x) = 1 :=
      (eq_div_iff hp.ne').1 hR'
    dsimp [p741D]
    linear_combination -he
  · exact EventuallyEq.rfl

private lemma p741D_analytic (b x : ℝ) (hb : -1/4 < b) (hs : -1/4 < p741shift b x) :
    AnalyticAt ℝ p741D (b,x) := by
  have h1 := p741A_analytic b x hb
  have hf : AnalyticAt ℝ (fun z : ℝ × ℝ => z.1) (b,x) := analyticAt_fst
  have ht : AnalyticAt ℝ (fun z : ℝ × ℝ => z.2) (b,x) := analyticAt_snd
  have h3 : AnalyticAt ℝ (fun z : ℝ × ℝ => p741shift z.1 z.2) (b,x) := by
    unfold p741shift
    exact hf.mul ht.neg.rexp'
  have h2 : AnalyticAt ℝ (fun z : ℝ × ℝ => cubicApprox (p741shift z.1 z.2) z.2) (b,x) :=
    AnalyticAt.comp₂ (h := fun z : ℝ × ℝ => cubicApprox z.1 z.2)
      (p741A_analytic (p741shift b x) x hs) h3 ht
  unfold p741D
  exact (h1.mul ((analyticAt_const (v := (1 : ℝ))).add (h3.mul h2))).sub
    (analyticAt_const (v := (1 : ℝ)))

private def p741U : Set (ℝ × ℝ) :=
  {z | -1/4 < z.1 ∧ -1/4 < p741shift z.1 z.2}

private lemma p741U_open : IsOpen p741U := by
  have h : Continuous (fun z : ℝ × ℝ => p741shift z.1 z.2) := by unfold p741shift; fun_prop
  exact (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const h)

private noncomputable def p741jet : ℕ → (ℝ × ℝ → ℝ)
  | 0 => p741D
  | n+1 => fun z => fderiv ℝ (p741jet n) z (0,1)

private lemma p741jet_analytic (n : ℕ) : AnalyticOnNhd ℝ (p741jet n) p741U := by
  induction n with
  | zero => rintro ⟨b,x⟩ ⟨hb,hs⟩; exact p741D_analytic b x hb hs
  | succ n ih =>
      intro z hz
      change AnalyticAt ℝ (fun w => fderiv ℝ (p741jet n) w (0,1)) z
      have heval := (ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt
        (fderiv ℝ (p741jet n) z)
      exact AnalyticAt.comp (f := fderiv ℝ (p741jet n)) heval (ih z hz).fderiv

private lemma p741jet_eq (n : ℕ) (b x : ℝ) (hz : (b,x) ∈ p741U) :
    iteratedDeriv n (fun t : ℝ => p741D (b,t)) x = p741jet n (b,x) := by
  induction n generalizing x with
  | zero => simp [p741jet]
  | succ n ih =>
      rw [iteratedDeriv_succ]
      have hc : ContinuousAt (fun t : ℝ => (b,t)) x := by fun_prop
      have hev := hc.tendsto.eventually (p741U_open.mem_nhds hz)
      have he : (iteratedDeriv n (fun t : ℝ => p741D (b,t))) =ᶠ[nhds x]
          (fun t : ℝ => p741jet n (b,t)) :=
        hev.mono fun t ht => ih t ht
      rw [he.deriv_eq]
      have hp : HasDerivAt (fun t : ℝ => (b,t)) (0,1) x :=
        (hasDerivAt_const x b).prodMk (hasDerivAt_id x)
      have hder : HasDerivAt (fun t : ℝ => p741jet n (b,t))
          (fderiv ℝ (p741jet n) (b,x) (0,1)) x :=
        HasFDerivAt.comp_hasDerivAt x
          ((p741jet_analytic n (b,x) hz).differentiableAt.hasFDerivAt) hp
      exact hder.deriv

private lemma p741zero_jet_of_O4 {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hO : f =O[atZeroPos] (fun x : ℝ => x^4)) :
    ∀ n < 4, iteratedDeriv n f 0 = 0 := by
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp
  by_contra! hn
  have ht : analyticOrderAt f 0 ≠ ⊤ := by
    intro hh; rw [hh] at hn; simp at hn
  let m := analyticOrderNatAt f 0
  have hm : (m : ℕ∞) = analyticOrderAt f 0 := Nat.cast_analyticOrderNatAt ht
  have hm4 : m < 4 := by exact_mod_cast (show (m : ℕ∞) < (4 : ℕ∞) from hm ▸ hn)
  obtain ⟨g,hg,hg0,he⟩ := (hf.analyticOrderAt_eq_natCast (n := m)).mp hm.symm
  have hsmall : f =o[atZeroPos] (fun x : ℝ => x^m) :=
    hO.trans_isLittleO ((isLittleO_pow_pow hm4).mono nhdsWithin_le_nhds)
  have hq := hsmall.tendsto_div_nhds_zero
  have he' : (fun x : ℝ => f x / x^m) =ᶠ[atZeroPos] g := by
    filter_upwards [he.filter_mono (show atZeroPos ≤ nhds 0 from nhdsWithin_le_nhds),
      self_mem_nhdsWithin] with x hx hxpos
    have hxp : 0 < x := hxpos
    rw [hx, sub_zero, smul_eq_mul]
    field_simp [hxp.ne']
  exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (hq.congr' he'))

private lemma p741jet_zero (n : ℕ) (hn : n < 4) (b : ℝ) (hb : -1/4 < b) :
    p741jet n (b,0) = 0 := by
  let V : Set ℝ := Set.Ioi (-1/4)
  have hmem (c : ℝ) (hc : c ∈ V) : (c, (0:ℝ)) ∈ p741U := by
    change -1/4 < c at hc
    exact ⟨hc, by simpa [p741shift] using hc⟩
  have hf : AnalyticOnNhd ℝ (fun c : ℝ => p741jet n (c,0)) V := by
    intro c hc
    exact (p741jet_analytic n (c,0) (hmem c hc)).along_fst
  have hp (c : ℝ) (hc : 0 < c) : p741jet n (c,0) = 0 := by
    have hc' : c ∈ V := by exact show -1/4 < c by linarith
    have ha : AnalyticAt ℝ (fun x : ℝ => p741D (c,x)) 0 :=
      (p741jet_analytic 0 (c,0) (hmem c hc')).along_snd
    rw [← p741jet_eq n c 0 (hmem c hc')]
    exact p741zero_jet_of_O4 ha (p741D_pos_order c hc) n hn
  have hev : (fun c : ℝ => p741jet n (c,0)) =ᶠ[nhds (1 : ℝ)] (fun _ => (0 : ℝ)) :=
    (eventually_gt_nhds (show (0:ℝ) < 1 by norm_num)).mono fun c hc => hp c hc
  exact (hf.eqOn_of_preconnected_of_eventuallyEq
    (fun _ _ => analyticAt_const) (convex_Ioi (-1/4 : ℝ)).isPreconnected
    (show (1:ℝ) ∈ V by norm_num [V]) hev) (show b ∈ V from hb)

private lemma p741D_uniform (a : ℝ) (ha : -1/4 < a) (ha0 : a ≤ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b ∈ Set.Icc a 0, ∀ x ∈ Set.Icc (0:ℝ) 1,
      |p741D (b,x)| ≤ C*x^4 := by
  let K : Set (ℝ × ℝ) := Set.Icc a 0 ×ˢ Set.Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ p741U := by
    rintro ⟨b,x⟩ ⟨hb,hx⟩
    exact ⟨ha.trans_le hb.1, ha.trans_le (p741shift_mem hb.1 hb.2 hx.1).1⟩
  have hcont : ContinuousOn (p741jet 4) K :=
    fun z hz => (p741jet_analytic 4 z (hKU hz)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  refine ⟨max M 0 / 6, by positivity, ?_⟩
  intro b hb x hx
  let f : ℝ → ℝ := fun t => p741D (b,t)
  have hf (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : ContDiffAt ℝ 4 f t :=
    (p741D_analytic b t (ha.trans_le hb.1)
      (ha.trans_le (p741shift_mem hb.1 hb.2 ht.1).1)).along_snd.contDiffAt
  have hfo : ContDiffOn ℝ 4 f (Set.Icc (0:ℝ) 1) :=
    fun t ht => (hf t ht).contDiffWithinAt
  have h0 : (0:ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hu : UniqueDiffOn ℝ (Set.Icc (0:ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hzero (j : ℕ) (hj : j < 4) :
      iteratedDerivWithin j f (Set.Icc (0:ℝ) 1) 0 = 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf 0 h0).of_le (by exact_mod_cast hj.le)) h0]
    rw [show iteratedDeriv j f 0 = p741jet j (b,0) from p741jet_eq j b 0 (hKU ⟨hb,h0⟩)]
    exact p741jet_zero j hj b (ha.trans_le hb.1)
  have hpoly : taylorWithinEval f 3 (Set.Icc (0:ℝ) 1) 0 x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hzero j (Finset.mem_range.mp hj)]
    simp
  have hbound (y : ℝ) (hy : y ∈ Set.Icc (0:ℝ) 1) :
      ‖iteratedDerivWithin (3+1) f (Set.Icc (0:ℝ) 1) y‖ ≤ max M 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hf y hy) hy]
    rw [show iteratedDeriv (3+1) f y = p741jet 4 (b,y) from p741jet_eq 4 b y (hKU ⟨hb,hy⟩)]
    exact (hM (b,y) ⟨hb,hy⟩).trans (le_max_left _ _)
  have hr := taylor_mean_remainder_bound (n := 3) (by norm_num : (0:ℝ) ≤ 1) hfo hx hbound
  rw [hpoly, sub_zero, Real.norm_eq_abs] at hr
  convert hr using 1 <;> norm_num [f, Nat.factorial] <;> ring

-- On negative parameter intervals the leading factor is strictly below 2.
private lemma p741A_uniform_small (a : ℝ) (ha : -1/4 < a) (ha0 : a ≤ 0) :
    ∀ᶠ x in atZeroPos, ∀ b ∈ Set.Icc a 0, cubicApprox b x ≤ 2 := by
  let C : ℝ := (-a)*(1-a)/(2*Real.rpow (1+4*a) (5/2 : ℝ))
  have hbase : 0 < 1+4*a := by linarith
  have hL : leadingFactor a < 2 := by
    have hs : 0 < Real.sqrt (1+4*a) := Real.sqrt_pos.2 hbase
    unfold leadingFactor
    apply (div_lt_iff₀ (by positivity : 0 < 1+Real.sqrt (1+4*a))).2
    linarith
  have hlim : Tendsto (fun x : ℝ => leadingFactor a * Real.exp (C*x^2))
      atZeroPos (nhds (leadingFactor a)) := by
    have hc : ContinuousAt (fun x : ℝ => leadingFactor a * Real.exp (C*x^2)) 0 := by fun_prop
    simpa using hc.tendsto.mono_left (show atZeroPos ≤ nhds 0 from nhdsWithin_le_nhds)
  filter_upwards [hlim.eventually (eventually_le_nhds hL), self_mem_nhdsWithin] with x hx hxpos
  intro b hb
  have hx0 : 0 ≤ x := (show 0 < x from hxpos).le
  have hbbase : 0 < 1+4*b := by linarith [hb.1]
  have hLead : leadingFactor b ≤ leadingFactor a := by
    unfold leadingFactor
    have hs : Real.sqrt (1+4*a) ≤ Real.sqrt (1+4*b) := Real.sqrt_le_sqrt (by linarith [hb.1])
    gcongr
  have hnum : -b*(1-b) ≤ -a*(1-a) := by
    have h := mul_nonneg (sub_nonneg.mpr hb.1) (show 0 ≤ 1-a-b by linarith [hb.2])
    nlinarith
  have hden : Real.rpow (1+4*a) (5/2 : ℝ) ≤ Real.rpow (1+4*b) (5/2 : ℝ) :=
    Real.rpow_le_rpow hbase.le (by linarith [hb.1]) (by norm_num)
  have hcoef : -b*(1-b)/(2*Real.rpow (1+4*b) (5/2 : ℝ)) ≤ C := by
    dsimp [C]
    have haN : 0 ≤ -a*(1-a) :=
      mul_nonneg (neg_nonneg.mpr ha0) (by linarith)
    have hpa : 0 < 2*Real.rpow (1+4*a) (5/2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hbase _)
    have hpb : 0 < 2*Real.rpow (1+4*b) (5/2 : ℝ) :=
      mul_pos (by norm_num) (Real.rpow_pos_of_pos hbbase _)
    have hdd := mul_le_mul_of_nonneg_left hden (by norm_num : (0 : ℝ) ≤ 2)
    have hinv := one_div_le_one_div_of_le hpa hdd
    simp only [one_div] at hinv
    simp only [div_eq_mul_inv]
    exact mul_le_mul hnum hinv (inv_nonneg.mpr hpb.le) haN
  have h1 : b*x/(1+4*b) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hb.2 hx0) hbbase.le
  have h3 : b*(1-b)*(1-14*b)*x^3/(6*(1+4*b)^4) ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonpos_of_nonneg _ (by linarith [hb.2])
    exact mul_nonpos_of_nonpos_of_nonneg hb.2 (by linarith [hb.2])
  have hp : exponentPrefix b x ≤ C*x^2 := by
    unfold exponentPrefix
    have h2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg x)
    linarith only [h1,h3,h2,
      show -(b*(1-b)*x^2/(2*Real.rpow (1+4*b) (5/2 : ℝ))) =
        (-b*(1-b)/(2*Real.rpow (1+4*b) (5/2 : ℝ)))*x^2 by ring]
  unfold cubicApprox
  exact (mul_le_mul hLead (Real.exp_le_exp.mpr hp) (Real.exp_pos _).le
    (p741leading_pos a).le).trans hx

private lemma p741orbit_bound (q D K : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (hD : 0 ≤ D)
    (E : ℕ → ℝ) (hK : ∀ n, E n ≤ K)
    (hstep : ∀ n, E n ≤ q*E (n+1)+D) : E 0 ≤ D/(1-q) := by
  have hq : 0 < 1-q := by linarith
  have key : ∀ n m : ℕ, E m ≤ q^n*K + D/(1-q) := by
    intro n
    induction n with
    | zero =>
        intro m
        have := div_nonneg hD hq.le
        simp only [pow_zero, one_mul]
        linarith [hK m]
    | succ n ih =>
        intro m
        have h1 := hstep m
        have h2 := mul_le_mul_of_nonneg_left (ih (m+1)) hq0
        have h3 : q*(q^n*K+D/(1-q))+D = q^(n+1)*K+D/(1-q) := by
          field_simp [hq.ne'] <;> ring
        linarith
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const K).add_const (D/(1-q))
  exact ge_of_tendsto' (by simpa using ht) (fun n => key n 0)

private lemma p741negative_error (a : ℝ) (ha : -1/4 < a) (ha0 : a ≤ 0) :
    (fun x => R a x - cubicApprox a x) =O[atZeroPos] (fun x : ℝ => x^4) := by
  obtain ⟨C,hC0,hC⟩ := p741D_uniform a ha ha0
  let q : ℝ := -4*a
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  refine IsBigO.of_bound (2*C/(1-q)) ?_
  filter_upwards [p741A_uniform_small a ha ha0,
    (show Set.Ioc (0:ℝ) 1 ∈ atZeroPos from Ioc_mem_nhdsGT (by norm_num))] with x hA hx
  let b : ℕ → ℝ := fun n => a * Real.exp (-x)^n
  have hb0 : b 0 = a := by simp [b]
  have hbs (n : ℕ) : b (n+1) = p741shift (b n) x := by
    simp [b,p741shift,pow_succ,mul_assoc]
  have hb (n : ℕ) : b n ∈ Set.Icc a 0 := by
    induction n with
    | zero => simpa [hb0] using (show a ∈ Set.Icc a 0 from ⟨le_rfl,ha0⟩)
    | succ n ih =>
        rw [hbs]
        exact p741shift_mem ih.1 ih.2 hx.1.le
  let E : ℕ → ℝ := fun n => |R (b n) x - cubicApprox (b n) x|
  have hr (n : ℕ) := p741R_neg_bounds (b n) x (ha.trans_le (hb n).1) (hb n).2 hx.1
  have hK (n : ℕ) : E n ≤ 4 := by
    have h1 := (hr n).2
    have h2 := hA (b n) (hb n)
    have hp := p741A_pos (b n) x
    dsimp [E]
    rw [abs_le]
    constructor <;> linarith [(hr n).1]
  have hstep (n : ℕ) : E n ≤ q*E (n+1)+2*C*x^4 := by
    have hreq := p741R_eq (b n) x (ha.trans_le (hb n).1) hx.1
    rw [← hbs n] at hreq
    have hden := p741den_bounds (ha.trans_le (hb (n+1)).1) (hb (n+1)).2
      (show R (b (n+1)) x ∈ Set.Icc (0:ℝ) 2 from ⟨by linarith [(hr (n+1)).1], (hr (n+1)).2⟩)
    have hprod : R (b n) x * (1+b (n+1)*R (b (n+1)) x) = 1 :=
      (eq_div_iff (by linarith [hden.1])).1 hreq
    have hD := hC (b n) (hb n) x ⟨hx.1.le,hx.2⟩
    have he : R (b n) x - cubicApprox (b n) x =
        R (b n) x * (-p741D (b n,x) + cubicApprox (b n) x*b (n+1)*
          (cubicApprox (b (n+1)) x-R (b (n+1)) x)) := by
      dsimp [p741D]
      rw [← hbs n]
      linear_combination cubicApprox (b n) x * hprod
    have hmul : |R (b n) x * cubicApprox (b n) x * b (n+1)| ≤ q := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith [(hr n).1] : 0 < R (b n) x),
        abs_of_pos (p741A_pos (b n) x), abs_of_nonpos (hb (n+1)).2]
      have h0 : 0 ≤ -b (n+1) := neg_nonneg.mpr (hb (n+1)).2
      dsimp [q]
      calc
        R (b n) x * cubicApprox (b n) x * -b (n+1) ≤ 2*2*(-b (n+1)) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (hr n).2 (hA _ (hb n)) (p741A_pos (b n) x).le
              (by norm_num)) h0
        _ ≤ -4*a := by linarith [(hb (n+1)).1]
    calc
      E n = |R (b n) x * (-p741D (b n,x)) +
          (R (b n) x * cubicApprox (b n) x * b (n+1)) *
            (cubicApprox (b (n+1)) x - R (b (n+1)) x)| := by
          dsimp [E]; rw [he]; congr 1; ring
      _ ≤ |R (b n) x * (-p741D (b n,x))| +
          |(R (b n) x * cubicApprox (b n) x * b (n+1)) *
            (cubicApprox (b (n+1)) x - R (b (n+1)) x)| := abs_add_le _ _
      _ ≤ q*E (n+1)+2*C*x^4 := by
          rw [abs_mul, abs_neg, abs_of_pos (by linarith [(hr n).1] : 0 < R (b n) x),
            abs_mul, abs_sub_comm (cubicApprox (b (n+1)) x)]
          have hleft : R (b n) x * |p741D (b n,x)| ≤ 2*(C*x^4) :=
            mul_le_mul (hr n).2 hD (abs_nonneg _) (by norm_num)
          have hright := mul_le_mul_of_nonneg_right hmul
            (abs_nonneg (R (b (n+1)) x-cubicApprox (b (n+1)) x))
          dsimp [E]
          linarith
  have he := p741orbit_bound q (2*C*x^4) 4 hq0 hq1 (by positivity) E hK hstep
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x^4)]
  have he' : |R a x-cubicApprox a x| ≤ (2*C*x^4)/(1-q) := by simpa [E,hb0] using he
  calc
    |R a x-cubicApprox a x| ≤ (2*C*x^4)/(1-q) := he'
    _ = (2*C/(1-q))*x^4 := by ring

private lemma p741error (a : ℝ) (ha : -1/4 < a) :
    (fun x => R a x - cubicApprox a x) =O[atZeroPos] (fun x : ℝ => x^4) := by
  by_cases hp : 0 < a
  · exact cubic_defect_O_x4 a hp
  · exact p741negative_error a ha (le_of_not_gt hp)

private lemma p741log_error (a : ℝ) (ha : -1/4 < a) :
    (fun x => ch07RLog a x - ch07RPrefix a x) =o[atZeroPos] (fun x : ℝ => x^3) := by
  have hA := p741A_limit a ha
  have hInv : Tendsto (fun x => (cubicApprox a x)⁻¹) atZeroPos (nhds (leadingFactor a)⁻¹) :=
    hA.inv₀ (p741leading_pos a).ne'
  have hI : (fun x => (cubicApprox a x)⁻¹) =O[atZeroPos] (fun _ => (1:ℝ)) :=
    isBigO_const_of_tendsto hInv one_ne_zero
  have hE : (fun x => R a x / cubicApprox a x - 1) =O[atZeroPos] (fun x : ℝ => x^4) := by
    have h := (p741error a ha).mul hI
    apply (by simpa only [mul_one] using h : (fun x => (R a x-cubicApprox a x)*(cubicApprox a x)⁻¹) =O[atZeroPos] (fun x : ℝ => x^4)).congr
    · intro x
      field_simp [(p741A_pos a x).ne'] <;> ring
    · intro x; rfl
  have h4 : Tendsto (fun x : ℝ => x^4) atZeroPos (nhds 0) := by
    have hc : ContinuousAt (fun x : ℝ => x^4) 0 := by fun_prop
    simpa using hc.tendsto.mono_left
      (show atZeroPos ≤ nhds (0:ℝ) from nhdsWithin_le_nhds)
  have hratio : Tendsto (fun x => R a x / cubicApprox a x) atZeroPos (nhds 1) := by
    simpa only [sub_add_cancel, zero_add] using (hE.trans_tendsto h4).add_const (1 : ℝ)
  have hLog : (fun x => Real.log (R a x / cubicApprox a x)) =O[atZeroPos]
      (fun x => R a x / cubicApprox a x - 1) := by
    refine IsBigO.of_bound (2 : ℝ) ?_
    filter_upwards [hratio.eventually
      (eventually_gt_nhds (show (1/2 : ℝ) < 1 by norm_num))] with x hx
    let y : ℝ := R a x / cubicApprox a x
    have hy : (1/2 : ℝ) < y := hx
    have hy0 : 0 < y := by linarith
    have hupper : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy0
    have hlower : 1 - y⁻¹ ≤ Real.log y := Real.one_sub_inv_le_log_of_pos hy0
    have hinv : y⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hy0).2 (by linarith)
    have hsub : 1-y ≤ |y-1| := by
      calc
        1-y ≤ |1-y| := le_abs_self _
        _ = |y-1| := abs_sub_comm _ _
    have he : y⁻¹ - 1 = (1-y)*y⁻¹ := by
      field_simp [hy0.ne'] <;> ring
    have hneg : -Real.log y ≤ 2 * |y - 1| := by
      calc
        -Real.log y ≤ y⁻¹ - 1 := by linarith only [hlower]
        _ = (1-y)*y⁻¹ := he
        _ ≤ |y - 1| * 2 := mul_le_mul hsub hinv (inv_nonneg.mpr hy0.le) (abs_nonneg (y - 1))
        _ = 2 * |y - 1| := mul_comm _ _
    change ‖Real.log y‖ ≤ 2 * ‖y-1‖
    simp only [Real.norm_eq_abs]
    rw [abs_le]
    constructor
    · linarith only [hneg]
    · linarith only [hupper, le_abs_self (y-1), abs_nonneg (y-1)]
  have hO : (fun x => Real.log (R a x / cubicApprox a x)) =O[atZeroPos] (fun x : ℝ => x^4) :=
    hLog.trans hE
  have hsmall := hO.trans_isLittleO x4_is_o_x3_atZeroPos
  apply hsmall.congr'
  · filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    have hp := p741R_pos a x ha hx'
    rw [ch07RLog, (p741bridge a x ha hx').1]
    change Real.log (R a x / cubicApprox a x) =
      Real.log (R a x / leadingFactor a) - exponentPrefix a x
    rw [Real.log_div hp.ne' (p741A_pos a x).ne', Real.log_div hp.ne' (p741leading_pos a).ne',
      cubicApprox, Real.log_mul (p741leading_pos a).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  · exact EventuallyEq.rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped Topology
open RNotes.PartI.Chapter07.Entry_7_4_1
open RNotes.PartI.Chapter07.Entry_7_4_1_Components
theorem solution (a : ℝ) (ha : -1 / 4 < a) :
    (∀ x : ℝ, 0 < x → 0 < ch07RR a x ∧
      ch07CFConverges (ch07RRNumerator a x) (fun _ => 1) ((ch07RR a x : ℝ) : ℂ)) ∧
    (fun x : ℝ => ch07RLog a x - ch07RPrefix a x)
      =o[nhdsWithin 0 (Set.Ioi 0)] (fun x : ℝ => x ^ 3) := by
  constructor
  · intro x hx
    obtain ⟨he,hcf⟩ := p741bridge a x ha hx
    rw [he]
    exact ⟨p741R_pos a x ha hx,hcf⟩
  · exact p741log_error a ha

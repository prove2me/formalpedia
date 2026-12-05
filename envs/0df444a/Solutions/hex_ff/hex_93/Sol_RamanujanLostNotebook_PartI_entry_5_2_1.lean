-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_5_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:05:22.750176+00:00
-- url     : https://prove2.me/submissions/21f2637a-7ebd-4172-b215-39848a12c2c2

import Definitions.hex_48.hex_c9.Def_RamanujanLostNotebook_PartI_ch05_ch05Continuants
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch05_ch05P
import Definitions.hex_d4.hex_91.Def_RamanujanLostNotebook_PartI_ch05_ch05Q
import Mathlib

set_option linter.all false
set_option linter.deprecated false

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Chapter 5: canonical numerators and denominators of continued fractions

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, Section 5.1,
printed page 125 (one-based PDF page 133), equations (5.1.1)–(5.1.3), and
Theorem 5.5.1 (printed page 141, PDF page 149) for general partial denominators.

For `b_0 + b_1/(d_1 + b_2/(d_2 + ⋯))` the canonical numerators and denominators
satisfy `P_{-1} = 1, Q_{-1} = 0, P_0 = 0, Q_0 = 1`,
`P_n = d_n P_{n-1} + b_n P_{n-2}`, `Q_n = d_n Q_{n-1} + b_n Q_{n-2}`, and the
`n`th approximant is `b_0 + P_n / Q_n`.  (With `d_n = 1` and `b_0 = 0` this is
exactly (5.1.2)–(5.1.3).)

Indexing: `gpq b d k` is the pair `(P_{k-1}, Q_{k-1})`; the sequences `b d` are
read at indices `n ≥ 1` (index `0` unused).
-/

namespace RNotes.PartI.Chapter05.ContinuedFractionDefs

variable {K : Type*} [CommRing K]

/-- `gpq b d k = (P_{k-1}, Q_{k-1})` for `b_0 + K(b_n / d_n)`. -/
def gpq (b d : ℕ → K) : ℕ → K × K
  | 0 => (1, 0)
  | 1 => (0, 1)
  | k + 2 => d (k + 1) • gpq b d (k + 1) + b (k + 1) • gpq b d k

/-- Canonical numerator `P_n` of `K(b_n/d_n)`. -/
def cfP (b d : ℕ → K) (n : ℕ) : K := (gpq b d (n + 1)).1

/-- Canonical denominator `Q_n` of `K(b_n/d_n)`. -/
def cfQ (b d : ℕ → K) (n : ℕ) : K := (gpq b d (n + 1)).2

/-- Canonical numerator `P_n` of `K(a_n/1)` as in (5.1.2)–(5.1.3). -/
def P (a : ℕ → K) (n : ℕ) : K := cfP a (fun _ => 1) n

/-- Canonical denominator `Q_n` of `K(a_n/1)` as in (5.1.2)–(5.1.3). -/
def Q (a : ℕ → K) (n : ℕ) : K := cfQ a (fun _ => 1) n

@[simp] lemma cfP_zero (b d : ℕ → K) : cfP b d 0 = 0 := rfl
@[simp] lemma cfQ_zero (b d : ℕ → K) : cfQ b d 0 = 1 := rfl
@[simp] lemma cfP_one (b d : ℕ → K) : cfP b d 1 = b 1 := by simp [cfP, gpq]
@[simp] lemma cfQ_one (b d : ℕ → K) : cfQ b d 1 = d 1 := by simp [cfQ, gpq]

lemma cfP_succ_succ (b d : ℕ → K) (n : ℕ) :
    cfP b d (n + 2) = d (n + 2) * cfP b d (n + 1) + b (n + 2) * cfP b d n := by
  show (d (n + 2) • gpq b d (n + 2) + b (n + 2) • gpq b d (n + 1)).1 = _
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
  rfl

lemma cfQ_succ_succ (b d : ℕ → K) (n : ℕ) :
    cfQ b d (n + 2) = d (n + 2) * cfQ b d (n + 1) + b (n + 2) * cfQ b d n := by
  show (d (n + 2) • gpq b d (n + 2) + b (n + 2) • gpq b d (n + 1)).2 = _
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  rfl

end RNotes.PartI.Chapter05.ContinuedFractionDefs

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Strict-disk continued fraction convergence

This file provides the basic finite bridge and convergence for continued fractions
with coefficients in a strict disk |c_j| ≤ r < 1/4.

Key results:
1. bp: the finite pair recurrence
2. tail: the tail approximants
3. limit: the actual limit
4. PQ_tendsto: convergence of P/Q to the limit
5. Q_ne_zero: denominator nonvanishing
6. periodic_data: periodic coefficient data
-/

namespace RNotes.PartI.Chapter05.StrictCF

open Filter Topology
open RNotes.PartI.Chapter05.ContinuedFractionDefs

/-- The step matrix applied to a vector. -/
def step (c : ℂ) (v : ℂ × ℂ) : ℂ × ℂ :=
  (c * v.2, v.1 + v.2)

lemma step_linear (c u v : ℂ) (x y : ℂ × ℂ) :
    step c (u • x + v • y) =
      u • step c x + v • step c y := by
  apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring

lemma step_smul (c u : ℂ) (x : ℂ × ℂ) :
    step c (u • x) = u • step c x := by
  apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring

/-- Run the step n times starting from k. -/
def run (b : ℕ → ℂ) (k : ℕ) : ℕ → (ℂ × ℂ) → (ℂ × ℂ)
  | 0, v => v
  | n+1, v => step (b k) (run b (k+1) n v)

/-- The finite pair at position k after n steps. -/
def bp (b : ℕ → ℂ) (k n : ℕ) : ℂ × ℂ :=
  run b k n (0,1)

lemma bp_zero (b : ℕ → ℂ) (k : ℕ) : bp b k 0 = (0,1) := rfl
lemma bp_one (b : ℕ → ℂ) (k : ℕ) : bp b k 1 = (b k,1) := by
  simp [bp,run,step]
lemma bp_succ (b : ℕ → ℂ) (k n : ℕ) :
    bp b k (n+1) = step (b k) (bp b (k+1) n) := rfl

/-- The recurrence relation for bp. -/
lemma bp_rec (b : ℕ → ℂ) (k n : ℕ) :
    bp b k (n+2) = bp b k (n+1) + b (k+n+1) • bp b k n := by
  induction n generalizing k with
  | zero =>
    rw [show 0+2=2 by decide, show 0+1=1 by decide]
    rw [show (2:ℕ)=1+1 by decide, bp_succ, bp_one, bp_one, bp_zero]
    apply Prod.ext <;> simp [step, smul_eq_mul] <;> ring
  | succ n ih =>
    change step (b k) (bp b (k+1) (n+2)) =
      step (b k) (bp b (k+1) (n+1)) +
        b (k+(n+1)+1) • step (b k) (bp b (k+1) n)
    rw [ih (k+1)]
    rw [show k+1+n+1=k+(n+1)+1 by omega]
    simpa only [one_smul] using
      step_linear (b k) 1 (b (k+(n+1)+1))
        (bp b (k+1) (n+1)) (bp b (k+1) n)

/-- The bp pair equals the canonical P,Q. -/
lemma bp_eq_PQ (b : ℕ → ℂ) (n : ℕ) :
    bp b 1 n = (P b n,Q b n) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [bp_one,P,Q]
  | more n hn hn1 =>
    rw [bp_rec,hn,hn1]
    rw [show 1+n+1=n+2 by omega]
    apply Prod.ext
    · simp [P,cfP_succ_succ,smul_eq_mul]
    · simp [Q,cfQ_succ_succ,smul_eq_mul]

/-- The tail approximant. -/
noncomputable def tail (b : ℕ → ℂ) (k n : ℕ) : ℂ :=
  (bp b k n).1 / (bp b k n).2

/-- Elements in the half-disk have denominator bounded away from zero. -/
lemma half_den (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    (1/2 : ℝ) ≤ ‖1+z‖ := by
  have h := norm_sub_le (1+z) z
  rw [add_sub_cancel_right,norm_one] at h
  linarith

lemma half_den_ne (z : ℂ) (hz : ‖z‖ ≤ 1/2) : 1+z ≠ 0 := by
  intro h
  have := half_den z hz
  rw [h,norm_zero] at this
  norm_num at this

/-- Algebraic step for the tail. -/
lemma tail_step_algebra (b : ℕ → ℂ) (k n : ℕ)
    (hd : (bp b (k+1) n).2 ≠ 0)
    (hz : 1+tail b (k+1) n ≠ 0) :
    (bp b k (n+1)).2 ≠ 0 ∧
      tail b k (n+1) = b k/(1+tail b (k+1) n) := by
  let p := bp b (k+1) n
  have he : p.1+p.2 = (1+p.1/p.2)*p.2 := by
    field_simp [show p.2 ≠ 0 from hd] <;> ring
  have hf : 1+p.1/p.2 ≠ 0 := hz
  constructor
  · change p.1+p.2 ≠ 0
    rw [he]
    exact mul_ne_zero hf hd
  · change b k*p.2/(p.1+p.2) = b k/(1+p.1/p.2)
    rw [he]
    have hp2 : p.2 ≠ 0 := hd
    symm
    apply (eq_div_iff (mul_ne_zero hf hp2)).2
    rw [← mul_assoc, div_mul_cancel₀ _ hf]

/-- Regularity and bounds for the tail. -/
lemma tail_regular (b : ℕ → ℂ) (r : ℝ)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    ∀ n k, 1 ≤ k →
      (bp b k n).2 ≠ 0 ∧ ‖tail b k n‖ ≤ 1/2 := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp [bp_zero,tail]
  | succ n ih =>
    intro k hk
    obtain ⟨hd,hsmall⟩ := ih (k+1) (by omega)
    obtain ⟨hden,hval⟩ := tail_step_algebra b k n hd
      (half_den_ne _ hsmall)
    refine ⟨hden,?_⟩
    rw [hval,norm_div]
    have hlow := half_den (tail b (k+1) n) hsmall
    apply (div_le_iff₀ (show 0 < ‖1+tail b (k+1) n‖ by linarith)).2
    linarith [hb k hk]

/-- The tail recurrence. -/
lemma tail_rec (b : ℕ → ℂ) (r : ℝ)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r)
    (k n : ℕ) (hk : 1 ≤ k) :
    tail b k (n+1) = b k/(1+tail b (k+1) n) := by
  obtain ⟨hd,hs⟩ := tail_regular b r hr hb n (k+1) (by omega)
  exact (tail_step_algebra b k n hd (half_den_ne _ hs)).2

/-- Contraction for the step map. -/
lemma step_contract (c x y : ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hc : ‖c‖ ≤ r)
    (hx : ‖x‖ ≤ 1/2) (hy : ‖y‖ ≤ 1/2) :
    ‖c/(1+x)-c/(1+y)‖ ≤ 4*r*‖x-y‖ := by
  have hx' := half_den x hx
  have hy' := half_den y hy
  have he : c/(1+x)-c/(1+y) =
      c*(y-x)/((1+x)*(1+y)) := by
    field_simp [half_den_ne x hx,half_den_ne y hy] <;> ring
  rw [he,norm_div,norm_mul,norm_mul,norm_sub_rev]
  have hd : (1/4 : ℝ) ≤ ‖1+x‖*‖1+y‖ := by
    nlinarith [mul_nonneg (show 0 ≤ ‖1+x‖-1/2 by linarith)
      (show 0 ≤ ‖1+y‖-1/2 by linarith)]
  have h0 : 0 < ‖1+x‖*‖1+y‖ := by linarith
  apply (div_le_iff₀ h0).2
  calc
    ‖c‖*‖x-y‖ ≤ r*‖x-y‖ :=
      mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = (4*r*‖x-y‖)*(1/4) := by ring
    _ ≤ (4*r*‖x-y‖)*(‖1+x‖*‖1+y‖) :=
      mul_le_mul_of_nonneg_left hd (by positivity)

/-- Difference bound for the tail. -/
lemma tail_diff (b : ℕ → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < 1/4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    ∀ n k, 1 ≤ k →
      ‖tail b k (n+1)-tail b k n‖ ≤ (1/2)*(4*r)^n := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have h := (tail_regular b r hr hb 1 k hk).2
    simpa [tail,bp_zero] using h
  | succ n ih =>
    intro k hk
    rw [tail_rec b r hr hb k (n+1) hk,tail_rec b r hr hb k n hk]
    calc
      _ ≤ 4*r*‖tail b (k+1) (n+1)-tail b (k+1) n‖ :=
        step_contract _ _ _ r hr0 (hb k hk)
          (tail_regular b r hr hb (n+1) (k+1) (by omega)).2
          (tail_regular b r hr hb n (k+1) (by omega)).2
      _ ≤ 4*r*((1/2)*(4*r)^n) :=
        mul_le_mul_of_nonneg_left (ih (k+1) (by omega)) (by positivity)
      _ = (1/2)*(4*r)^(n+1) := by rw [pow_succ]; ring

/-- The actual limit. -/
noncomputable def limit (b : ℕ → ℂ) (k : ℕ) : ℂ :=
  limUnder atTop (tail b k)

/-- Specification of the limit. -/
theorem limit_spec (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    Tendsto (tail b k) atTop (𝓝 (limit b k)) ∧
      ‖limit b k‖ ≤ 1/2 := by
  have hC : CauchySeq (tail b k) := by
    refine cauchySeq_of_le_geometric (4*r) (1/2) (by linarith) ?_
    intro n
    rw [dist_eq_norm,norm_sub_rev]
    exact tail_diff b r hr0 hr hb n k hk
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hC
  have hlim : limit b k = x := hx.limUnder_eq
  rw [hlim]
  refine ⟨hx,?_⟩
  apply le_of_tendsto_of_tendsto hx.norm tendsto_const_nhds
  filter_upwards with n
  exact (tail_regular b r hr hb n k hk).2

/-- The limit satisfies the recurrence. -/
theorem limit_rec (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (k : ℕ) (hk : 1 ≤ k) :
    limit b k = b k/(1+limit b (k+1)) := by
  obtain ⟨h1,_⟩ := limit_spec b r hr0 hr hb k hk
  obtain ⟨h2,hsmall⟩ := limit_spec b r hr0 hr hb (k+1) (by omega)
  have ht : Tendsto (fun n => b k/(1+tail b (k+1) n))
      atTop (𝓝 (b k/(1+limit b (k+1)))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add h2)
      (half_den_ne _ hsmall)
  have he : (fun n => tail b k (n+1)) =
      (fun n => b k/(1+tail b (k+1) n)) := by
    funext n
    exact tail_rec b r hr hb k n hk
  rw [← he] at ht
  exact tendsto_nhds_unique (h1.comp (tendsto_add_atTop_nat 1)) ht

/-- Convergence of P/Q to the limit. -/
theorem PQ_tendsto (b : ℕ → ℂ) (r : ℝ)
    (hr0 : 0 ≤ r) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) :
    Tendsto (fun n => P b n/Q b n) atTop (𝓝 (limit b 1)) := by
  have he : (fun n => P b n/Q b n) = tail b 1 := by
    funext n
    unfold tail
    rw [bp_eq_PQ]
  rw [he]
  exact (limit_spec b r hr0 hr hb 1 (by decide)).1

/-- The denominator Q never vanishes. -/
theorem Q_ne_zero (b : ℕ → ℂ) (r : ℝ) (hr : r < 1/4)
    (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r) (n : ℕ) : Q b n ≠ 0 := by
  have h := (tail_regular b r hr hb n 1 (by decide)).1
  rw [bp_eq_PQ] at h
  exact h

end RNotes.PartI.Chapter05.StrictCF

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Periodic continued fraction algebra

This file provides the algebraic machinery for periodic continued fractions,
including the dominant root selection for quadratic equations.

Key results:
1. dominant_root: The dominant root of d²-d-w=0
2. period_value: The limit value for periodic CFs
-/

namespace RNotes.PartI.Chapter05.PeriodAlgebra

/-- Square of the principal square root. -/
private lemma half_sq (z : ℂ) :
    (z^(1/2 : ℂ))^2=z := by
  rw [show (1/2 : ℂ)=((2:ℕ):ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z (by decide)

/-- The principal square root has nonnegative real part. -/
theorem half_re_nonneg (z : ℂ) : 0≤(z^(1/2 : ℂ)).re := by
  by_cases hz : z=0
  · subst z
    simp
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re]
  have hi : (Complex.log z*(1/2:ℂ)).im=(Complex.log z).im/2 := by
    norm_num [Complex.mul_im,Complex.div_re,Complex.div_im] <;>
      simp only [div_eq_mul_inv, one_mul]
  rw [hi]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Complex.neg_pi_lt_log_im z])
      (by linarith [Complex.log_im_le_pi z]))

/-- The dominant root of d²-d-w=0. -/
theorem dominant_root (w d : ℂ)
    (hw : 0<(1+4*w).re)
    (hd : d^2-d-w=0) (hbig : ‖w‖<‖d‖^2) :
    d=(1+(1+4*w)^(1/2:ℂ))/2 := by
  let s : ℂ := (1+4*w)^(1/2:ℂ)
  let p : ℂ := (1+s)/2
  let n : ℂ := (1-s)/2
  have hs : s^2=1+4*w := half_sq _
  have hs0 : 0≤ s.re := half_re_nonneg _
  have hsr : 0<s.re := by
    by_contra! hh
    have hzero : s.re=0 := le_antisymm hh hs0
    have he := congrArg Complex.re hs
    simp [pow_two,Complex.mul_re,hzero] at he
    have hw' : 0 < 1 + 4 * w.re := by
      norm_num [Complex.add_re, Complex.mul_re] at hw
      exact hw
    have hnonpos : -(s.im * s.im) ≤ 0 :=
      neg_nonpos.mpr (mul_self_nonneg s.im)
    rw [he] at hnonpos
    exact (not_lt_of_ge hnonpos) hw'
  have hf : (d-p)*(d-n)=0 := by
    dsimp [p,n]
    linear_combination hd-(1/4:ℂ)*hs
  rcases mul_eq_zero.mp hf with hp | hn
  · exact sub_eq_zero.mp hp
  · have hdn : d=n := sub_eq_zero.mp hn
    have hprod : p*n= -w := by
      dsimp [p,n]
      linear_combination -(1/4:ℂ)*hs
    have hns : ‖n‖^2 < ‖p‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply]
      dsimp [p,n]
      norm_num [Complex.div_re,Complex.div_im,Complex.add_re,
        Complex.sub_re,Complex.add_im,Complex.sub_im]
      nlinarith [hsr]
    have hnp : ‖n‖≤‖p‖ := by
      by_contra! hh
      nlinarith [sq_nonneg (‖n‖-‖p‖),norm_nonneg n,norm_nonneg p,
        mul_pos (sub_pos.mpr hh) (show 0<‖n‖+‖p‖ by linarith [norm_nonneg p])]
    have hle : ‖n‖^2≤‖w‖ := by
      calc
        ‖n‖^2=‖n‖*‖n‖ := by ring
        _≤‖p‖*‖n‖ := mul_le_mul_of_nonneg_right hnp (norm_nonneg n)
        _=‖w‖ := by rw [← norm_mul,hprod,norm_neg]
    rw [hdn] at hbig
    linarith

/-- The limit value for periodic continued fractions. -/
theorem period_value (p₀ p₁ q₀ q₁ L w : ℂ)
    (hq₀ : q₀≠0)
    (htrace : p₀+q₁=1)
    (hdet : p₀*q₁-p₁*q₀= -w)
    (hfix : p₀*L+p₁=(q₀*L+q₁)*L)
    (hbig : ‖w‖<‖q₀*L+q₁‖^2)
    (hw : 0<(1+4*w).re) :
    L=(p₀+(1/2)*(-1+(1+4*w)^(1/2:ℂ)))/q₀ := by
  let d := q₀*L+q₁
  have hd : d^2-d-w=0 := by
    dsimp [d]
    linear_combination -q₀*hfix+(q₀*L+q₁)*htrace-hdet
  have hr := dominant_root w d hw hd hbig
  change q₀*L+q₁=(1+(1+4*w)^(1/2:ℂ))/2 at hr
  apply (eq_div_iff hq₀).2
  linear_combination hr-htrace

end RNotes.PartI.Chapter05.PeriodAlgebra

end

section
set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 5.2.1 (Lost Notebook p. 46)

Source: Andrews–Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 131,
one-based PDF page 139 (locator printed page 126 / PDF 134 is the section
start; the restated entry is on printed page 131).

Notation (Section 5.1, printed p. 125): `R(a) := a/(1 + aq/(1 + aq^2/(1 + ⋯)))`
(5.1.5), whose value is by convention the limit of the approximants
`P_n(a)/Q_n(a) = a/(1 + aq/(1 + ⋯ + aq^{n-1}/1))` (partial numerators
`a_n = a q^{n-1}`, recurrences (5.1.3)).


*Entry 5.2.1.* Let `q` be a primitive `m`th root of unity and `|a| < 1/4`.  Then
`R(a) = (P_{m-1}(a) + ½{-1 + √(1 + 4a^m)}) / Q_{m-1}(a)`, where
`P_{m-1}(a)/Q_{m-1}(a) = a/(1 + aq/(1 + ⋯ + aq^{m-2}/1))`.

Encoding: `R(a)` exists and equals the right side, i.e. the approximants tend
to it.  `√` is the principal square root `(·)^(1/2 : ℂ)`; since
`|4a^m| < 1`, `1 + 4a^m` lies in the right half plane, where this is the
unambiguous branch.

Numerical check (mpmath, 40 digits, 4000 approximants): `(h,m) ∈ {(1,1),(1,2),
(1,5),(2,7),(3,8),(5,12)}`, `q = e^{2πih/m}`, `a ∈ {0.1+0.15i, -0.2+0.05i, 0.24}`:
all residuals `< 3e-40`.  Verdict: TRUE.

Proof: Via StrictCF convergence and limit evaluation for primitive roots of unity.
-/

namespace RNotes.PartI.Chapter05.Entry_5_2_1

open Filter Topology RNotes.PartI.Chapter05.ContinuedFractionDefs
open RNotes.PartI.Chapter05.StrictCF

/-- Partial numerators of `R(a)`: `a_n = a q^{n-1}` for `n ≥ 1`. -/
def numer (a q : ℂ) (n : ℕ) : ℂ := a * q ^ (n - 1)

private lemma primitive_root_norm_eq_one (m : ℕ) (q : ℂ)
    (hq : IsPrimitiveRoot q m) (hm : 0 < m) : ‖q‖ = 1 := by
  have hpow : ‖q‖ ^ m = 1 := by
    calc
      ‖q‖ ^ m = ‖q ^ m‖ := by rw [norm_pow]
      _ = 1 := by rw [hq.pow_eq_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp hpow

/-! Auxiliary transfer algebra. All positions in this auxiliary run are zero-based. -/

-- Definitional projection rules, independent of the core simp-lemma names.
private lemma pair_fst_reduce {α β : Type*} (x : α) (y : β) :
    (x, y).1 = x := rfl

private lemma pair_snd_reduce {α β : Type*} (x : α) (y : β) :
    (x, y).2 = y := rfl

private def gStep {R : Type*} [CommRing R] (c : R) (v : R × R) : R × R :=
  (c * v.2, v.1 + v.2)

private def gRun {R : Type*} [CommRing R] (b : ℕ → R) (k : ℕ) :
    ℕ → (R × R) → (R × R)
  | 0, v => v
  | n + 1, v => gStep (b k) (gRun b (k + 1) n v)

private lemma gRun_snoc {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ)
    (v : R × R) :
    gRun b k (n + 1) v = gRun b k n (gStep (b (k + n)) v) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change gStep (b k) (gRun b (k + 1) (n + 1) v) =
      gStep (b k) (gRun b (k + 1) n (gStep (b (k + (n + 1))) v))
    rw [ih (k + 1), show k + 1 + n = k + (n + 1) by omega]

private lemma gRun_first {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) :
    gRun b k (n + 1) (1, 0) = gRun b k n (0, 1) := by
  rw [gRun_snoc]
  simp [gStep]

private lemma gRun_columns {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (v : R × R) :
    gRun b k n v =
      (v.1 * (gRun b k n (1, 0)).1 + v.2 * (gRun b k n (0, 1)).1,
       v.1 * (gRun b k n (1, 0)).2 + v.2 * (gRun b k n (0, 1)).2) := by
  induction n generalizing k with
  | zero =>
    apply Prod.ext <;> simp [gRun]
  | succ n ih =>
    simp only [gRun]
    rw [ih (k + 1)]
    apply Prod.ext <;> simp only [gStep, pair_fst_reduce, pair_snd_reduce] <;> ring

private lemma gRun_translate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (v : R × R) :
    gRun b (k + 1) n v = gRun (fun j => b (j + 1)) k n v := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [gRun]
    rw [ih (k + 1)]

private lemma gRun_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → R) (k n : ℕ) (v : R × R) :
    (f (gRun b k n v).1, f (gRun b k n v).2) =
      gRun (fun j => f (b j)) k n (f v.1, f v.2) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have h1 := congrArg Prod.fst (ih (k + 1))
    have h2 := congrArg Prod.snd (ih (k + 1))
    try simp only [pair_fst_reduce, pair_snd_reduce] at h1 h2
    simp only [gRun, gStep, pair_fst_reduce, pair_snd_reduce, map_mul, map_add]
    rw [h1, h2]

private def gTrace {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) : R :=
  (gRun b k n (1, 0)).1 + (gRun b k n (0, 1)).2

private lemma gTrace_translate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) :
    gTrace b (k + 1) n = gTrace (fun j => b (j + 1)) k n := by
  unfold gTrace
  rw [gRun_translate b k n (1, 0), gRun_translate b k n (0, 1)]

private lemma gTrace_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (b : ℕ → R) (k n : ℕ) :
    f (gTrace b k n) = gTrace (fun j => f (b j)) k n := by
  unfold gTrace
  rw [map_add]
  have h1 := congrArg Prod.fst (gRun_map f b k n (1, 0))
  have h2 := congrArg Prod.snd (gRun_map f b k n (0, 1))
  simp only [pair_fst_reduce, pair_snd_reduce, map_one, map_zero] at h1 h2
  rw [h1, h2]

/-- Trace is unchanged by rotating a full period. -/
private lemma gTrace_rotate {R : Type*} [CommRing R] (b : ℕ → R)
    (k n : ℕ) (hp : b (k + (n + 1)) = b k) :
    gTrace b k (n + 1) = gTrace b (k + 1) (n + 1) := by
  unfold gTrace
  have h1 : gRun b k (n + 1) (1, 0) =
      gStep (b k) (gRun b (k + 1) n (1, 0)) := rfl
  have h2 : gRun b k (n + 1) (0, 1) =
      gStep (b k) (gRun b (k + 1) n (0, 1)) := rfl
  rw [h1, h2, gRun_first b (k + 1) n,
    gRun_snoc b (k + 1) n (0, 1)]
  rw [show k + 1 + n = k + (n + 1) by omega, hp]
  simp only [gStep, pair_fst_reduce, pair_snd_reduce, mul_one, zero_add]
  rw [gRun_columns b (k + 1) n (b k, 1)]
  simp only [pair_fst_reduce, pair_snd_reduce, one_mul]
  ring

private lemma zeroRun_e2 (k n : ℕ) :
    gRun (fun _ : ℕ => (0 : ℂ)) k n (0, 1) = (0, 1) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [gRun, ih (k + 1)]
    simp [gStep]

private lemma gTrace_zero (k n : ℕ) :
    gTrace (fun _ : ℕ => (0 : ℂ)) k (n + 1) = 1 := by
  unfold gTrace
  rw [gRun_first]
  simp [zeroRun_e2]

private lemma gRun_deg (b : ℕ → Polynomial ℂ)
    (hb : ∀ k, (b k).natDegree ≤ 1) (k n : ℕ) :
    (gRun b k n (0, 1)).1.natDegree ≤ n ∧
      (gRun b k n (0, 1)).2.natDegree ≤ n := by
  induction n generalizing k with
  | zero => simp [gRun]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (k + 1)
    change (b k * (gRun b (k + 1) n (0, 1)).2).natDegree ≤ n + 1 ∧
      ((gRun b (k + 1) n (0, 1)).1 +
        (gRun b (k + 1) n (0, 1)).2).natDegree ≤ n + 1
    constructor
    · simpa only [Nat.add_comm] using
        Polynomial.natDegree_mul_le_of_le (hb k) h2
    · exact (Polynomial.natDegree_add_le_of_degree_le h1 h2).trans
        (Nat.le_succ n)

private lemma gTrace_deg (b : ℕ → Polynomial ℂ)
    (hb : ∀ k, (b k).natDegree ≤ 1) (k n : ℕ) :
    (gTrace b k (n + 1)).natDegree ≤ n := by
  unfold gTrace
  rw [gRun_first]
  change ((gRun b k n (0, 1)).1 +
    ((gRun b (k + 1) n (0, 1)).1 +
      (gRun b (k + 1) n (0, 1)).2)).natDegree ≤ n
  exact Polynomial.natDegree_add_le_of_degree_le
    (gRun_deg b hb k n).1
    (Polynomial.natDegree_add_le_of_degree_le
      (gRun_deg b hb (k + 1) n).1 (gRun_deg b hb (k + 1) n).2)

private lemma coeff_comp_scale (p : Polynomial ℂ) (q : ℂ) (j : ℕ) :
    (p.comp (Polynomial.X * Polynomial.C q)).coeff j = p.coeff j * q ^ j := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hr]
    ring
  | monomial n a =>
    have he : Polynomial.C a * (Polynomial.X * Polynomial.C q) ^ n =
        Polynomial.C (a * q ^ n) * Polynomial.X ^ n := by
      rw [mul_pow, map_mul, map_pow]
      ring
    rw [Polynomial.monomial_comp, he, Polynomial.C_mul_X_pow_eq_monomial]
    by_cases h : n = j
    · subst j
      simp
    · simp [Polynomial.coeff_monomial, h]

/-- The trace polynomial has degree below the order and is invariant under
multiplying its variable by the primitive root. Thus only the constant
coefficient survives; the constant coefficient is one. -/
private lemma trace_root (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) : gTrace (fun j => a * q ^ j) 0 m = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let b : ℕ → Polynomial ℂ := fun j => Polynomial.X * (Polynomial.C q) ^ j
  let p : Polynomial ℂ := gTrace b 0 (n + 1)
  have hbdeg : ∀ j, (b j).natDegree ≤ 1 := by
    intro j
    calc
      (b j).natDegree ≤ (Polynomial.X : Polynomial ℂ).natDegree +
          ((Polynomial.C q) ^ j).natDegree := Polynomial.natDegree_mul_le
      _ = 1 := by
        rw [← map_pow, Polynomial.natDegree_X, Polynomial.natDegree_C] <;> norm_num
  have hpdeg : p.natDegree ≤ n := gTrace_deg b hbdeg 0 n
  have hrot : gTrace b 0 (n + 1) = gTrace b 1 (n + 1) := by
    apply gTrace_rotate
    change Polynomial.X * (Polynomial.C q) ^ (0 + (n + 1)) =
      Polynomial.X * (Polynomial.C q) ^ 0
    simp only [Nat.zero_add, pow_zero, ← map_pow, hq.pow_eq_one, map_one]
  have hc : p.comp (Polynomial.X * Polynomial.C q) = p := by
    let f := Polynomial.compRingHom (Polynomial.X * Polynomial.C q)
    have hmap := gTrace_map f b 0 (n + 1)
    change p.comp (Polynomial.X * Polynomial.C q) =
      gTrace (fun j => f (b j)) 0 (n + 1) at hmap
    have hshift : (fun j => f (b j)) = fun j => b (j + 1) := by
      funext j
      change (Polynomial.X * (Polynomial.C q) ^ j).comp
        (Polynomial.X * Polynomial.C q) =
          Polynomial.X * (Polynomial.C q) ^ (j + 1)
      rw [Polynomial.mul_comp, Polynomial.X_comp, Polynomial.pow_comp,
        Polynomial.C_comp, pow_succ]
      ring
    rw [hshift, ← gTrace_translate b 0 (n + 1)] at hmap
    exact hmap.trans hrot.symm
  have heval0 : p.eval 0 = 1 := by
    have hmap := gTrace_map (Polynomial.evalRingHom (0 : ℂ)) b 0 (n + 1)
    have hb0 : (fun j => Polynomial.evalRingHom (0 : ℂ) (b j)) =
        fun _ : ℕ => (0 : ℂ) := by
      funext j
      simp [b]
    rw [hb0, gTrace_zero] at hmap
    exact hmap
  have hp1 : p = 1 := by
    apply Polynomial.ext
    intro j
    by_cases hj : j = 0
    · subst j
      rw [Polynomial.coeff_zero_eq_eval_zero, heval0]
      simp
    · have hcoeff1 : (1 : Polynomial ℂ).coeff j = 0 := by
        simp [Polynomial.coeff_one, hj, Ne.symm hj]
      rw [hcoeff1]
      by_cases hlarge : n < j
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (hpdeg.trans_lt hlarge)
      · have hqj : q ^ j ≠ 1 := hq.pow_ne_one_of_pos_of_lt hj (by omega)
        have h := congrArg (fun r : Polynomial ℂ => r.coeff j) hc
        change (p.comp (Polynomial.X * Polynomial.C q)).coeff j = p.coeff j at h
        rw [coeff_comp_scale] at h
        have hzero : p.coeff j * (q ^ j - 1) = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hqj)
  have hmap := gTrace_map (Polynomial.evalRingHom a) b 0 (n + 1)
  have hba : (fun j => Polynomial.evalRingHom a (b j)) =
      fun j => a * q ^ j := by
    funext j
    simp [b]
  rw [hba] at hmap
  change p.eval a = gTrace (fun j => a * q ^ j) 0 (n + 1) at hmap
  rw [hp1, Polynomial.eval_one] at hmap
  exact hmap.symm

private def gDet {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) : R :=
  (gRun b k n (1, 0)).1 * (gRun b k n (0, 1)).2 -
    (gRun b k n (0, 1)).1 * (gRun b k n (1, 0)).2

private lemma gDet_snoc {R : Type*} [CommRing R] (b : ℕ → R) (k n : ℕ) :
    gDet b k (n + 1) = -(b (k + n)) * gDet b k n := by
  unfold gDet
  rw [gRun_first b k n, gRun_snoc b k n (0, 1)]
  simp only [gStep, pair_fst_reduce, pair_snd_reduce, mul_one, zero_add]
  rw [gRun_columns b k n (b (k + n), 1)]
  simp only [pair_fst_reduce, pair_snd_reduce, one_mul]
  ring

private lemma triangular_succ (n : ℕ) :
    (n + 1) * ((n + 1) - 1) / 2 = n * (n - 1) / 2 + n := by
  cases n with
  | zero => decide
  | succ n =>
    change (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1)
    rw [show (n + 1 + 1) * (n + 1) =
      (n + 1) * n + 2 * (n + 1) by ring]
    rw [Nat.add_mul_div_left _ _ (by norm_num)]

private lemma gDet_geom (a q : ℂ) (n : ℕ) :
    gDet (fun j => a * q ^ j) 0 n = (-a) ^ n * q ^ (n * (n - 1) / 2) := by
  induction n with
  | zero => simp [gDet, gRun]
  | succ n ih =>
    rw [gDet_snoc, ih, triangular_succ, pow_succ (-a), pow_add] <;>
      (try simp only [Nat.zero_add]) <;> ring

private lemma root_tri (m : ℕ) (q : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) :
    q ^ (m * (m - 1) / 2) = (-1 : ℂ) ^ (m - 1) := by
  by_cases he : m % 2 = 0
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = t * 2 := ⟨m / 2, by omega⟩
    have he' : m * (m - 1) = (t * (m - 1)) * 2 := by
      rw [ht]
      ring
    have htri : m * (m - 1) / 2 = t * (m - 1) := by omega
    have hneg : q ^ t = (-1 : ℂ) :=
      (hq.pow hm ht).eq_neg_one_of_two_right
    rw [htri, pow_mul, hneg]
  · obtain ⟨t, ht⟩ : ∃ t : ℕ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
    have e : m - 1 = 2 * t := by omega
    have he' : m * (m - 1) = (m * t) * 2 := by
      rw [e]
      ring
    have htri : m * (m - 1) / 2 = m * t := by omega
    rw [htri, pow_mul, hq.pow_eq_one, one_pow, e, pow_mul]
    norm_num

private lemma det_root (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m)
    (hm : 0 < m) : gDet (fun j => a * q ^ j) 0 m = -(a ^ m) := by
  rw [gDet_geom, root_tri m q hq hm]
  have hpow (x : ℂ) : x ^ m = x ^ (m - 1) * x := by
    calc
      x ^ m = x ^ ((m - 1) + 1) := by congr 1 <;> omega
      _ = x ^ (m - 1) * x := pow_succ _ _
  rw [hpow (-a)]
  calc
    (-a) ^ (m - 1) * (-a) * (-1) ^ (m - 1) =
        ((-a) ^ (m - 1) * (-1) ^ (m - 1)) * (-a) := by ring
    _ = -(a ^ m) := by
      rw [← mul_pow, show (-a) * (-1 : ℂ) = a by ring, hpow a]
      ring

private lemma run_bridge (a q : ℂ) (k n : ℕ) (v : ℂ × ℂ) :
    run (numer a q) (k + 1) n v =
      gRun (fun j => a * q ^ j) k n v := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change step (a * q ^ ((k + 1) - 1))
      (run (numer a q) (k + 1 + 1) n v) =
      gStep (a * q ^ k) (gRun (fun j => a * q ^ j) (k + 1) n v)
    rw [show k + 1 - 1 = k by omega, ih (k + 1)] <;> rfl

private lemma bp_period (b : ℕ → ℂ) (m : ℕ)
    (hp : ∀ k, 1 ≤ k → b (k + m) = b k) (n k : ℕ) (hk : 1 ≤ k) :
    bp b (k + m) n = bp b k n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [bp_succ]
    rw [hp k hk, show k + m + 1 = k + 1 + m by omega,
      ih (k + 1) (by omega)]

/-- Apply a finite transfer to the actual terminal limit vector. The scalar
factor is a product of nonvanishing (1 + tail-limit) denominators. -/
private lemma run_limit_vector (b : ℕ → ℂ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r < 1 / 4) (hb : ∀ k, 1 ≤ k → ‖b k‖ ≤ r)
    (n k : ℕ) (hk : 1 ≤ k) :
    ∃ d : ℂ, run b k n (limit b (k + n), 1) = d • (limit b k, 1) ∧
      (1 / 2 : ℝ) ^ n ≤ ‖d‖ := by
  induction n generalizing k with
  | zero =>
    exact ⟨1, by simp [run], by norm_num⟩
  | succ n ih =>
    obtain ⟨d, hd, hnorm⟩ := ih (k + 1) (by omega)
    have hs := (limit_spec b r hr0 hr hb (k + 1) (by omega)).2
    have hl := limit_rec b r hr0 hr hb k hk
    have hstep : step (b k) (limit b (k + 1), 1) =
        (1 + limit b (k + 1)) • (limit b k, 1) := by
      apply Prod.ext
      · change b k * 1 = (1 + limit b (k + 1)) * limit b k
        rw [hl]
        field_simp [half_den_ne _ hs] <;> ring
      · change limit b (k + 1) + 1 = (1 + limit b (k + 1)) * 1
        ring
    refine ⟨d * (1 + limit b (k + 1)), ?_, ?_⟩
    · change step (b k) (run b (k + 1) n (limit b (k + (n + 1)), 1)) = _
      rw [show k + (n + 1) = k + 1 + n by omega, hd, step_smul,
        hstep, smul_smul]
    · rw [pow_succ, norm_mul]
      exact mul_le_mul hnorm (half_den _ hs) (by norm_num) (norm_nonneg d)

/-- Limit evaluation for primitive m-th root of unity. -/
theorem limit_eval (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m) (hm : 0 < m)
    (ha : ‖a‖ < 1 / 4) :
    limit (numer a q) 1 =
      (P (numer a q) (m - 1) + (1 / 2) * (-1 + (1 + 4 * a ^ m) ^ (1 / 2 : ℂ))) /
        Q (numer a q) (m - 1) := by
  let b : ℕ → ℂ := numer a q
  let c : ℕ → ℂ := fun j => a * q ^ j
  let L : ℂ := limit b 1
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hqnorm : ‖q‖ = 1 := primitive_root_norm_eq_one m q hq hm
  have hb : ∀ k : ℕ, 1 ≤ k → ‖b k‖ ≤ ‖a‖ := by
    intro k hk
    simp [b, numer, norm_mul, norm_pow, hqnorm]
  have hperb : ∀ k : ℕ, 1 ≤ k → b (k + m) = b k := by
    intro k hk
    change a * q ^ (k + m - 1) = a * q ^ (k - 1)
    rw [show k + m - 1 = k - 1 + m by omega, pow_add,
      hq.pow_eq_one, mul_one]
  have hper : limit b (1 + m) = L := by
    have ht : tail b (1 + m) = tail b 1 := by
      funext n
      unfold tail
      rw [bp_period b m hperb n 1 (by decide)]
    change limUnder atTop (tail b (1 + m)) = limUnder atTop (tail b 1)
    rw [ht]
  obtain ⟨d, hd, hbound⟩ :=
    run_limit_vector b ‖a‖ (norm_nonneg a) ha hb m 1 (by decide)
  rw [hper] at hd
  let u : ℂ × ℂ := gRun c 0 m (1, 0)
  let v : ℂ × ℂ := gRun c 0 m (0, 1)
  have hu : u = (P b (m - 1), Q b (m - 1)) := by
    have h := gRun_first c 0 (m - 1)
    rw [show m - 1 + 1 = m by omega] at h
    change gRun c 0 m (1, 0) = _
    rw [h]
    change gRun (fun j => a * q ^ j) 0 (m - 1) (0, 1) = _
    rw [← run_bridge a q 0 (m - 1) (0, 1)]
    exact bp_eq_PQ b (m - 1)
  have htrace : u.1 + v.2 = 1 := trace_root m q a hq hm
  have hdet : u.1 * v.2 - v.1 * u.2 = -(a ^ m) :=
    det_root m q a hq hm
  have hrun : gRun c 0 m (L, 1) = d • (L, 1) := by
    change gRun (fun j => a * q ^ j) 0 m (L, 1) = _
    rw [← run_bridge a q 0 m (L, 1)]
    exact hd
  rw [gRun_columns c 0 m (L, 1)] at hrun
  have hfirst : L * u.1 + v.1 = d * L := by
    simpa only [pair_fst_reduce, pair_snd_reduce, Prod.smul_fst, smul_eq_mul,
      one_mul, u, v] using congrArg Prod.fst hrun
  have hsecond : L * u.2 + v.2 = d := by
    simpa only [pair_fst_reduce, pair_snd_reduce, Prod.smul_snd, smul_eq_mul,
      one_mul, mul_one, u, v] using congrArg Prod.snd hrun
  have hD : u.2 * L + v.2 = d := by
    linear_combination hsecond
  have hfix : u.1 * L + v.1 = (u.2 * L + v.2) * L := by
    rw [hD]
    linear_combination hfirst
  have hpow : ‖a‖ ^ m < (1 / 4 : ℝ) ^ m :=
    pow_lt_pow_left₀ ha (norm_nonneg a) (ne_of_gt hm)
  have hbig : ‖a ^ m‖ < ‖u.2 * L + v.2‖ ^ 2 := by
    rw [hD, norm_pow]
    calc
      ‖a‖ ^ m < (1 / 4 : ℝ) ^ m := hpow
      _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
        calc
          (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ 2) ^ m := by norm_num
          _ = ((1 / 2 : ℝ) ^ m) ^ 2 := by
            rw [← pow_mul, ← pow_mul, Nat.mul_comm 2 m]
      _ ≤ ‖d‖ ^ 2 := pow_le_pow_left₀ (by positivity) hbound 2
  have hquarter : (1 / 4 : ℝ) ^ m ≤ 1 / 4 := by
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [pow_succ]
    have hh : (1 / 4 : ℝ) ^ n ≤ (1 : ℝ) ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    rw [one_pow] at hh
    linarith
  have hsmall : ‖a ^ m‖ < 1 / 4 := by
    rw [norm_pow]
    exact hpow.trans_le hquarter
  have hneg := Complex.re_le_norm (-(a ^ m))
  rw [Complex.neg_re, norm_neg] at hneg
  have hw : 0 < (1 + 4 * a ^ m).re := by
    norm_num [Complex.add_re, Complex.mul_re]
    linarith
  have hQ : u.2 ≠ 0 := by
    rw [hu]
    exact Q_ne_zero b ‖a‖ ha hb (m - 1)
  have hres := RNotes.PartI.Chapter05.PeriodAlgebra.period_value
    u.1 v.1 u.2 v.2 L (a ^ m) hQ htrace hdet hfix hbig hw
  rw [hu] at hres
  exact hres

/-- Entry 5.2.1. -/
theorem entry_5_2_1 (m : ℕ) (q a : ℂ) (hq : IsPrimitiveRoot q m) (hm : 0 < m)
    (ha : ‖a‖ < 1 / 4) :
    Tendsto (fun n => P (numer a q) n / Q (numer a q) n) atTop
      (𝓝 ((P (numer a q) (m - 1) + (1 / 2) * (-1 + (1 + 4 * a ^ m) ^ (1 / 2 : ℂ))) /
        Q (numer a q) (m - 1))) := by
  letI : NeZero m := ⟨ne_of_gt hm⟩
  have hqnorm : ‖q‖ = 1 := primitive_root_norm_eq_one m q hq hm
  have hb : ∀ k : ℕ, 1 ≤ k → ‖numer a q k‖ ≤ ‖a‖ := by
    intro k hk
    simp [numer, norm_mul, norm_pow, hqnorm]
  have hconv := PQ_tendsto (numer a q) ‖a‖ (norm_nonneg a) ha hb
  have heval := limit_eval m q a hq hm ha
  simpa only [heval] using hconv

end RNotes.PartI.Chapter05.Entry_5_2_1

end


/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_5_2_1`

Title: Small-parameter fraction at primitive roots.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 5, Entry 5.2.1, p. 131, eq. (5.2.12).
Follows from: `RNotes.PartI.Chapter05.Entry_5_2_1.entry_5_2_1` (module `RNotes.PartI.Chapter05.Entry_5_2_1`); nonvanishing of denominators from `RNotes.PartI.Chapter05.StrictCF.Q_ne_zero`; no statement def (Chapter05 Statements.lean holds only a source-locator list).
Difference: extra conjunct ∀ N, ch05Q ... N ≠ 0, not part of entry_5_2_1; obtain it from `RNotes.PartI.Chapter05.StrictCF.Q_ne_zero (Entry_5_2_1.numer a q) ‖a‖ ha hb N`, where hb needs ‖q‖ = 1 (the entry file's `primitive_root_norm_eq_one` is private, so reprove it).
Difference: continued fractions use the platform ch05P b0 a b / ch05Q b0 a b (continuant pairs with P_(-1)=1, P_0=b0, Q_(-1)=0, Q_0=1) vs rnote `RNotes.PartI.Chapter05.ContinuedFractionDefs.cfP`/`cfQ` (and `P`/`Q` = cfP/cfQ with denominators 1); same recurrence, so ch05P 0 = cfP and ch05Q b0 = cfQ by induction (unchecked in Lean). Numerators fun k => a * q ^ (k - 1) are exactly `Entry_5_2_1.numer a q`.
Difference: limit written (P_(m-1) + (-1 + (1 + 4a^m)^(1/2))/2) / Q_(m-1) vs rnote (P_(m-1) + (1/2) * (-1 + ...)) / Q_(m-1); ring rewrite.
Difference: argument order (m hm a q hq ha) vs rnote (m q a hq hm ha).
-/
open Filter Topology
namespace RamanujanLostNotebook.PartI

open RNotes.PartI.Chapter05.ContinuedFractionDefs

-- gpq uses index n+1 for the canonical pair (P_n,Q_n).
-- The platform stores the preceding pair as well, with b0 = 0.
private lemma p521_state (b d : ℕ → ℂ) (n : ℕ) :
    ch05Continuants 0 b d n =
      (((gpq b d n).1, (gpq b d (n+1)).1),
       ((gpq b d n).2, (gpq b d (n+1)).2)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change
      (let t := ch05Continuants 0 b d n
       ((t.1.2, d (n+1)*t.1.2+b (n+1)*t.1.1),
        (t.2.2, d (n+1)*t.2.2+b (n+1)*t.2.1))) =
      (((gpq b d (n+1)).1, (gpq b d (n+2)).1),
       ((gpq b d (n+1)).2, (gpq b d (n+2)).2))
    have hnext : gpq b d (n+2) =
        d (n+1) • gpq b d (n+1) + b (n+1) • gpq b d n := rfl
    rw [ih, hnext]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul]

private lemma p521_P (b : ℕ → ℂ) (n : ℕ) :
    ch05P 0 b (fun _ => 1) n = P b n := by
  unfold ch05P P cfP
  rw [p521_state]

private lemma p521_Q (b : ℕ → ℂ) (n : ℕ) :
    ch05Q 0 b (fun _ => 1) n = Q b n := by
  unfold ch05Q Q cfQ
  rw [p521_state]

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter05.ContinuedFractionDefs
theorem solution (m : ℕ) (hm : 0 < m) (a q : ℂ)
    (hq : IsPrimitiveRoot q m) (ha : ‖a‖ < (1 / 4 : ℝ)) :
    (∀ N : ℕ, ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N ≠ 0) ∧
    Tendsto (fun N : ℕ =>
      ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N /
        ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) N) atTop
      (𝓝 ((ch05P 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) (m - 1) +
        (-1 + (1 + 4 * a ^ m) ^ (1 / 2 : ℂ)) / 2) /
        ch05Q 0 (fun k => a * q ^ (k - 1)) (fun _ => 1) (m - 1))) := by
  have hqnorm : ‖q‖ = 1 := by
    have hpow : ‖q‖ ^ m = 1 := by
      calc
        ‖q‖ ^ m = ‖q ^ m‖ := by rw [norm_pow]
        _ = 1 := by rw [hq.pow_eq_one, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg q) (Nat.ne_of_gt hm)).mp hpow
  have hb : ∀ k : ℕ, 1 ≤ k →
      ‖RNotes.PartI.Chapter05.Entry_5_2_1.numer a q k‖ ≤ ‖a‖ := by
    intro k hk
    simp [RNotes.PartI.Chapter05.Entry_5_2_1.numer, norm_mul, norm_pow, hqnorm]
  have hfun : (fun k : ℕ => a * q ^ (k - 1)) =
      RNotes.PartI.Chapter05.Entry_5_2_1.numer a q := rfl
  rw [hfun]
  simp only [p521_P, p521_Q]
  constructor
  · intro N
    exact RNotes.PartI.Chapter05.StrictCF.Q_ne_zero
      (RNotes.PartI.Chapter05.Entry_5_2_1.numer a q) ‖a‖ ha hb N
  · have hscale : (-1 + (1 + 4*a^m)^(1/2:ℂ))/2 =
        (1/2:ℂ)*(-1 + (1 + 4*a^m)^(1/2:ℂ)) := by ring
    rw [hscale]
    exact RNotes.PartI.Chapter05.Entry_5_2_1.entry_5_2_1 m q a hq hm ha

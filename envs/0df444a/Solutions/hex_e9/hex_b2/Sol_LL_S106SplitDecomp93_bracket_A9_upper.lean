-- Prove2me | solution 1 for LL_S106SplitDecomp93.bracket_A9_upper
-- status  : ACCEPTED   (prove)
-- author  : @Barry Zhou
-- created : 2026-12-12T21:16:56.91467+00:00
-- url     : https://prove2.me/submissions/e73ac20f-ccfc-4519-ae73-7f122f5510f1

-- OpenAI Codex for Barry Zhou. Riesel and Vaughan, On sums of primes.
-- Reduce the slow prime series to logarithmic moments at integer arguments.
import Mathlib
import Definitions.hex_65.hex_0b.Def_LL_S106SplitDecomp93_A0
import Definitions.hex_b3.hex_32.Def_LL_S106SplitDecomp93_A1
import Definitions.hex_d0.hex_27.Def_LL_S106SplitDecomp93_A3
import Definitions.hex_6d.hex_c8.Def_LL_S106SplitDecomp93_A9

open Real

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

noncomputable section
namespace APrime
open scoped ArithmeticFunction.vonMangoldt LSeries.notation

def Z (k : ℕ) := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^k
def D (k : ℕ) := ∑' n : ℕ, Real.log n/(n:ℝ)^k
def F (k : ℕ) := ∑' p : ℕ, if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0

-- At positive integer arguments the zero term vanishes on both sides.
private lemma term_real (k : ℕ) (hk : 2 ≤ k) (f : ℕ → ℝ) (g : ℕ → ℂ)
    (he : ∀ n, g n = (f n : ℂ)) :
    LSeries.term g (k : ℂ) = fun n => ((f n / (n : ℝ)^k : ℝ) : ℂ) := by
  have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  funext n
  rw [LSeries.term_of_ne_zero' hk0, he, Complex.cpow_natCast]
  push_cast
  rfl

private lemma arg_gt (k : ℕ) (hk : 2 ≤ k) : 1 < (k : ℂ).re := by
  rw [Complex.natCast_re]
  exact_mod_cast (show 1 < k by omega)

theorem summable_Z (k : ℕ) (hk : 2 ≤ k) : Summable (fun n : ℕ => (1:ℝ)/(n:ℝ)^k) := by
  have h := LSeriesSummable_one_iff.mpr (arg_gt k hk)
  rw [LSeriesSummable, term_real k hk (fun _ => 1) 1 (by simp)] at h
  exact Complex.summable_ofReal.mp h

private lemma summable_vm (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => Λ n / (n : ℝ)^k) := by
  have h := ArithmeticFunction.LSeriesSummable_vonMangoldt (arg_gt k hk)
  rw [LSeriesSummable, term_real k hk (fun n => Λ n) ↗Λ (fun _ => rfl)] at h
  exact Complex.summable_ofReal.mp h

-- All positive powers of a fixed prime contribute one geometric series.
private lemma prime_tail (k : ℕ) (hk : 2 ≤ k) (p : Nat.Primes) :
    (∑' j : ℕ, Λ ((p : ℕ)^(j+1)) / (((p : ℕ)^(j+1) : ℕ) : ℝ)^k) =
    Real.log (p : ℕ) / (((p : ℕ) : ℝ)^k - 1) := by
  let b := ((p : ℕ) : ℝ)^k
  have hb : 1 < b := one_lt_pow₀ (by exact_mod_cast p.prop.one_lt) (by omega)
  have hb0 : 0 < b := by linarith
  have hbinv : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  calc
    _ = ∑' j : ℕ, (Real.log (p : ℕ) / b) * (b⁻¹)^j := by
      refine tsum_congr fun j => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop, Nat.cast_pow, ← pow_mul,
        Nat.mul_comm (j+1) k, pow_mul, pow_succ]
      change Real.log (p : ℕ) / (b^j * b) = _
      rw [inv_pow, div_eq_mul_inv, mul_inv, div_eq_mul_inv]
      ring
    _ = Real.log (p : ℕ) / (b - 1) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hbinv]
      have h1 : 0 < b - 1 := sub_pos.mpr hb
      have h2 : 0 < 1 - b⁻¹ := sub_pos.mpr hbinv
      field_simp

private lemma has_F (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun p : ℕ => if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0)
      (∑' n : ℕ, Λ n / (n : ℝ)^k) := by
  let g (n : ℕ) := Λ n / (n : ℝ)^k
  let f (p : ℕ) := Real.log p / ((p:ℝ)^k - 1)
  have hg : Summable g := summable_vm k hk
  have hs : Function.support g ⊆ {n | IsPrimePow n} := by
    intro n hn
    by_contra h
    exact hn (by simp [g, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h])
  have hprod : Summable (fun z : Nat.Primes × ℕ => g ((z.1 : ℕ)^(z.2+1))) :=
    hg.comp_injective (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective)
  have hp : HasSum (fun p : Nat.Primes => f p) (∑' n : ℕ, g n) := by
    rw [tsum_eq_tsum_primes_of_support_subset_prime_powers hg hs]
    exact hprod.prod.hasSum.congr_fun (fun p => (prime_tail k hk p).symm)
  have hi := (hasSum_subtype_iff_indicator (s := {n : ℕ | n.Prime}) (f := f)).mp hp
  refine hi.congr_fun fun p => ?_
  by_cases h : p.Prime <;> simp [Set.indicator, f, h]

theorem summable_F (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun p : ℕ => if p.Prime then Real.log p / ((p:ℝ)^k - 1) else 0) :=
  (has_F k hk).summable

-- Apply the Dirichlet convolution Λ * 1 = log to the two convergent sums.
private lemma has_D (k : ℕ) (hk : 2 ≤ k) :
    HasSum (fun n : ℕ => Real.log n/(n:ℝ)^k) (Z k * F k) := by
  have hz : LSeriesHasSum 1 k (Z k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun _ => 1) 1 (by simp), Complex.hasSum_ofReal]
    exact (summable_Z k hk).hasSum
  have hf : LSeriesHasSum ↗Λ k (F k : ℂ) := by
    rw [LSeriesHasSum, term_real k hk (fun n => Λ n) ↗Λ (fun _ => rfl), Complex.hasSum_ofReal]
    unfold F
    rw [(has_F k hk).tsum_eq]
    exact (summable_vm k hk).hasSum
  have h := hf.convolution hz
  rw [ArithmeticFunction.convolution_vonMangoldt_const_one, LSeriesHasSum,
    term_real k hk (fun n => Real.log n) ↗Complex.log (fun n => Complex.natCast_log.symm),
    mul_comm, ← Complex.ofReal_mul, Complex.hasSum_ofReal] at h
  exact h

theorem summable_D (k : ℕ) (hk : 2 ≤ k) :
    Summable (fun n : ℕ => Real.log n/(n:ℝ)^k) :=
  (has_D k hk).summable

theorem identity (k : ℕ) (hk : 2 ≤ k) : D k = Z k * F k :=
  (has_D k hk).tsum_eq

end APrime
end

open Finset

namespace AFinite
def sumQ (f : ℕ → ℚ) : ℕ → ℚ
  | 0 => 0
  | n+1 => sumQ f n + f n

def tQ (n : ℕ) : ℚ := ((n:ℚ) - 2^n.log2) / (n + 2^n.log2 : ℚ)
def poly (t : ℚ) := sumQ (fun i => t^(2*i+1) / (2*i+1 : ℚ)) 11
def lo (n : ℕ) : ℚ :=
  if n = 0 then 0 else n.log2 * (6931471803 / 10000000000 : ℚ) + 2*poly (tQ n)
def hi (n : ℕ) : ℚ :=
  if n = 0 then 0 else n.log2 * (6931471808 / 10000000000 : ℚ) +
    2*(poly (tQ n) + tQ n ^ 23 / (1-tQ n^2))

def logSum (f : ℕ → ℚ) (k : ℕ) := sumQ (fun n => f n / (n:ℚ)^k) 128
def invSum (k : ℕ) := sumQ (fun n => 1/(n:ℚ)^k) 128
def primeSum (f : ℕ → ℚ) := sumQ (fun n => if n.Prime then
    f n / ((n:ℚ)*(n+1)*(n^3-1)) else 0) 128

set_option maxRecDepth 5000
set_option maxHeartbeats 8000000

theorem ztwo :
    1637090969 / 10^9 ≤ invSum 2 ∧ invSum 2 ≤ 1637090970 / 10^9 := by decide +kernel

theorem zthree :
    1202026146 / 10^9 ≤ invSum 3 ∧ invSum 3 ≤ 1202026147 / 10^9 := by decide +kernel

theorem dtwo :
    891680849 / 10^9 ≤ logSum lo 2 ∧ logSum hi 2 ≤ 891680851 / 10^9 := by decide +kernel

theorem dthree :
    197961750 / 10^9 ≤ logSum lo 3 ∧ logSum hi 3 ≤ 197961751 / 10^9 := by decide +kernel

theorem primes :
    20582934 / 10^9 ≤ primeSum lo ∧ primeSum hi ≤ 20582935 / 10^9 := by decide +kernel

end AFinite

open Finset
namespace AFinite

lemma sum_cast (f : ℕ → ℚ) (m : ℕ) :
    (sumQ f m : ℝ) = ∑ n ∈ range m, (f n : ℝ) := by
  induction m with
  | zero => simp [sumQ]
  | succ m ih => rw [sumQ,Rat.cast_add,ih,sum_range_succ]

lemma log_bounds (n : ℕ) : (lo n : ℝ) ≤ Real.log n ∧ Real.log n ≤ (hi n : ℝ) := by
  by_cases hn : n = 0
  · simp [lo,hi,hn]
  have hn' : 0 < (n : ℝ) := by positivity
  let b : ℝ := 2^n.log2
  have hb : 0 < b := by unfold b; positivity
  have hbn : b ≤ n := by unfold b; exact_mod_cast Nat.log2_self_le hn
  let t := (tQ n : ℝ)
  have ht : t = ((n:ℝ)-b)/(n+b) := by
    unfold t tQ b
    push_cast
    rfl
  have h0 : 0 ≤ t := ht.symm ▸ div_nonneg (sub_nonneg.mpr hbn) (by positivity)
  have h1 : t < 1 := by rw [ht]; exact (div_lt_one (by positivity)).mpr (by linarith)
  have he : (1+t)/(1-t) = (n:ℝ)/b := by
    rw [div_eq_div_iff (by linarith) hb.ne',ht]
    field_simp
    ring
  have hpoly : (poly (tQ n) : ℝ) =
      ∑ i ∈ range 11, t^(2*i+1)/(2*i+1:ℝ) := by
    rw [poly, sum_cast]
    unfold t
    push_cast
    rfl
  have hl := Real.sum_range_le_log_div h0 h1 11
  have hu := Real.log_div_le_sum_range_add h0 h1 11
  rw [he,Real.log_div hn'.ne' hb.ne',← hpoly] at hl hu
  have hlog : Real.log b = n.log2 * Real.log 2 := Real.log_pow _ _
  have ha := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) n.log2)
  have hz := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) n.log2)
  rw [lo,hi,if_neg hn,if_neg hn]
  push_cast
  constructor
  · linarith only [hl,hlog,ha]
  · change _ ≤ _ + 2 * ((poly (tQ n) : ℝ) + t^23/(1-t^2))
    linarith only [hu,hlog,hz]

lemma inv_cast (k : ℕ) :
    (invSum k : ℝ) = ∑ n ∈ range 128, 1 / (n:ℝ)^k := by
  rw [invSum,sum_cast]
  push_cast
  rfl

lemma log_compare (k : ℕ) :
    (logSum lo k : ℝ) ≤ ∑ n ∈ range 128, Real.log n / (n:ℝ)^k ∧
    ∑ n ∈ range 128, Real.log n / (n:ℝ)^k ≤ (logSum hi k : ℝ) := by
  unfold logSum
  rw [sum_cast,sum_cast]
  push_cast
  exact ⟨sum_le_sum fun i _ => div_le_div_of_nonneg_right (log_bounds i).1 (by positivity),
    sum_le_sum fun i _ => div_le_div_of_nonneg_right (log_bounds i).2 (by positivity)⟩

noncomputable def rem (n : ℕ) : ℝ := if n.Prime then
    Real.log n / ((n:ℝ)*(n+1)*(n^3-1)) else 0

lemma prime_cast (f : ℕ → ℚ) :
    (primeSum f : ℝ) = ∑ n ∈ range 128, if n.Prime then
    (f n:ℝ) / ((n:ℝ)*(n+1)*(n^3-1)) else 0 := by
  rw [primeSum,sum_cast]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> push_cast <;> rfl

lemma prime_compare :
    0.020582934 ≤ ∑ n ∈ range 128, rem n ∧ ∑ n ∈ range 128, rem n ≤ 0.020582935 := by
  have h : (0.020582934:ℝ) ≤ primeSum lo ∧ (primeSum hi:ℝ) ≤ 0.020582935 := by
    have h₁ := Rat.cast_le (K:=ℝ) |>.mpr primes.1
    have h₂ := Rat.cast_le (K:=ℝ) |>.mpr primes.2
    norm_num at h₁ h₂ ⊢
    exact ⟨h₁,h₂⟩
  rw [prime_cast,prime_cast] at h
  have hpos (n : ℕ) (hn : n.Prime) : 0 ≤ (n:ℝ)*(n+1)*(n^3-1) := by
    have : (1:ℝ) ≤ n := by exact_mod_cast hn.one_le
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ this))
  refine ⟨h.1.trans (sum_le_sum ?_), le_trans (sum_le_sum ?_) h.2⟩
  · intro n _
    unfold rem
    split_ifs with hn
    · exact div_le_div_of_nonneg_right (log_bounds n).1 (hpos n hn)
    · exact le_rfl
  · intro n _
    unfold rem
    split_ifs with hn
    · exact div_le_div_of_nonneg_right (log_bounds n).2 (hpos n hn)
    · exact le_rfl

end AFinite

open Finset
namespace AFinite
lemma rem_nonneg (p : ℕ) : 0 ≤ rem p := by
  unfold rem
  split_ifs with hp
  · have h : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact div_nonneg (Real.log_nonneg h) (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ h)))
  · exact le_rfl

private lemma rem_step (p : ℕ) (hp : (128:ℝ) ≤ p) :
    rem p ≤ 1/(20*((p:ℝ)-1)^3) - 1/(20*(p:ℝ)^3) := by
  have hx : 0 < (p:ℝ) := by linarith
  have hx' : 0 < (p:ℝ)-1 := by linarith
  have h₂ : (2:ℝ)^2 ≤ (p:ℝ)^2 := by gcongr; linarith
  have h₃ : (2:ℝ)^3 ≤ (p:ℝ)^3 := by gcongr; linarith
  have hlog : Real.log p ≤ p / 20 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (p:ℝ)/2^7 by positivity)
    rw [Real.log_div hx.ne' (by norm_num),Real.log_pow] at h
    norm_num at h
    linarith only [h,hp,Real.log_two_lt_d9]
  calc
    rem p ≤ 1/(20*(p:ℝ)^4) := by
      unfold rem
      split_ifs
      · have ha : 0 < (p:ℝ)^3-1 := by linarith
        have hden : (p:ℝ)^5 ≤ (p:ℝ)*(p+1)*(p^3-1) := by
          have hh : (p:ℝ)^3 ≥ p+1 := by nlinarith only [h₂,hp,mul_le_mul_of_nonneg_right h₂ hx.le]
          nlinarith only [mul_le_mul_of_nonneg_left hh hx.le]
        have hm := mul_le_mul_of_nonneg_right hlog (by positivity : 0 ≤ 20*(p:ℝ)^4)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hm,hden]
      · positivity
    _ ≤ _ := by
      field_simp
      have hh : (p:ℝ)^3 ≥ p^2 := by
        nlinarith only [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ p by linarith) (sq_nonneg (p:ℝ))]
      nlinarith only [h₂,hh,hp,mul_le_mul_of_nonneg_left h₂ hx.le]

theorem correction : Summable rem ∧
    0.020582934 ≤ ∑' n, rem n ∧ ∑' n, rem n ≤ 0.020582960 := by
  let f (i : ℕ) := 1/(20*((i:ℝ)+127)^3)
  have h (N : ℕ) : (∑ i ∈ range N, rem (i+128)) ≤ 0.000000025 := by
    calc
      _ ≤ ∑ i ∈ range N, (f i - f (i+1)) := by
        refine sum_le_sum fun i _ => ?_
        have h := rem_step (i+128) (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i])
        apply h.trans_eq
        unfold f
        push_cast
        ring
      _ = f 0 - f N := sum_range_sub' f N
      _ ≤ f 0 := sub_le_self _ (by dsimp [f]; positivity)
      _ ≤ _ := by norm_num [f]
  have hs : Summable rem :=
    (summable_nat_add_iff 128).mp (summable_of_sum_range_le (fun i => rem_nonneg (i+128)) h)
  refine ⟨hs, ?_⟩
  rw [← hs.sum_add_tsum_nat_add 128]
  exact ⟨prime_compare.1.trans (le_add_of_nonneg_right (tsum_nonneg fun _ => rem_nonneg _)),
    (add_le_add prime_compare.2 (Real.tsum_le_of_sum_range_le (fun i => rem_nonneg (i+128)) h)).trans
      (by norm_num)⟩

end AFinite

noncomputable section
namespace ATail
open Filter Finset
open scoped Topology

set_option maxHeartbeats 1400000

/-- Squeeze a positive series between two telescoping first differences. -/
private lemma enclose {l h f : ℝ → ℝ}
    (hl : Tendsto l atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0))
    (hf : ∀ x : ℝ, 128 ≤ x → 0 ≤ f x)
    (lo : ∀ x : ℝ, 128 ≤ x → l x - l (x+1) ≤ f x)
    (hi : ∀ x : ℝ, 128 ≤ x → f x ≤ h x - h (x+1)) :
    l 128 ≤ (∑' n : ℕ, f ((n : ℝ)+128)) ∧ (∑' n : ℕ, f ((n : ℝ)+128)) ≤ h 128 := by
  let F (n : ℕ) := f ((n : ℝ) + 128)
  let Δ (u : ℝ → ℝ) (n : ℕ) := u ((n : ℝ)+128) - u ((n : ℝ)+128+1)
  have telesc (u : ℝ → ℝ) (hu : Tendsto u atTop (𝓝 0)) :
      Tendsto (fun n : ℕ => ∑ i ∈ range n, Δ u i) atTop (𝓝 (u 128)) := by
    have he (n : ℕ) : (∑ i ∈ range n, Δ u i) = u 128 - u ((n:ℝ)+128) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ,ih]
        unfold Δ
        rw [Nat.cast_succ,add_right_comm (n:ℝ) 1 128]
        ring
    have ht : Tendsto (fun n : ℕ => (n:ℝ)+128) atTop atTop :=
      tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 128))
        tendsto_natCast_atTop_atTop
    simp_rw [he]
    simpa [Function.comp_def] using (tendsto_const_nhds (x := u 128)).sub (hu.comp ht)
  have hn (n : ℕ) : (128:ℝ) ≤ n + 128 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hf' : ∀ n, 0 ≤ F n := fun n => hf _ (hn n)
  have hi' : ∀ n, F n ≤ Δ h n := fun n => hi _ (hn n)
  have hs : HasSum (Δ h) (h 128) :=
    (hasSum_iff_tendsto_nat_of_nonneg (fun n => (hf' n).trans (hi' n)) _).mpr (telesc h hh)
  have hF := Summable.of_nonneg_of_le hf' hi' hs.summable
  exact ⟨le_of_tendsto_of_tendsto' (telesc l hl) hF.hasSum.tendsto_sum_nat
    (fun n => sum_le_sum fun i _ => lo _ (hn i)),
    (hF.tsum_le_tsum hi' hs.summable).trans hs.tsum_eq.le⟩

private def L (x : ℝ) := 1/x - 1/(2*x^2) + 1/(3*x^3) - 1/(4*x^4)

private lemma log_step (x : ℝ) (hx : 128 ≤ x) :
    L x - 2/x^5 ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ L x + 2/x^5 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1/x < 1 := (div_lt_iff₀ hx0).mpr (by linarith)
  have hs : |-(1/x)| < 1 := by rw [abs_neg, abs_of_pos (by positivity : 0 < 1/x)]; exact hx1
  have h := Real.abs_log_sub_add_sum_range_le hs 4
  have hp : (∑ i ∈ range 4, (-(1/x))^(i+1) / ((i:ℝ)+1)) = -L x := by
    norm_num [sum_range_succ,L]
    ring
  have he : Real.log (1 - -(1/x)) = Real.log (x+1) - Real.log x := by
    rw [show 1 - -(1/x) = (x+1)/x by field_simp; ring,
      Real.log_div (by positivity) hx0.ne']
  rw [hp,he,abs_neg (1/x),abs_of_pos (by positivity : 0 < 1/x)] at h
  have hu : (1/x)^5 / (1-1/x) ≤ 2/x^5 := by
    have hh : 0 < 1 - 1/x := by linarith
    rw [div_le_iff₀ hh]
    field_simp
    linarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h.trans hu)
  constructor <;> linarith only [h₁,h₂]

/-- Approximate antiderivatives in the variable 1/x. -/
private def Z (p : ℝ → ℝ) (x : ℝ) := x⁻¹ * p x⁻¹
private def D (p c : ℝ → ℝ) (x : ℝ) := Real.log x * Z p x + Z c x

private lemma zlim {p : ℝ → ℝ} (hp : Continuous p) : Tendsto (Z p) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  unfold Z
  simpa [Function.comp_def] using ht.mul ((hp.tendsto 0).comp ht)

private lemma dlim {p c : ℝ → ℝ} (hp : Continuous p) (hc : Continuous c) :
    Tendsto (D p c) atTop (𝓝 0) := by
  have ht : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hl : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  rw [show D p c = (fun x => Real.log x / x * p x⁻¹ + Z c x) by funext x; rw [D,Z]; ring]
  simpa [Function.comp_def] using (hl.mul ((hp.tendsto 0).comp ht)).add (zlim hc)

private lemma lower {k : ℕ} {p c : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hz : ∀ x : ℝ, 128 ≤ x → Z p x - Z p (x+1) ≤ 1/x^k)
    (hc : ∀ x : ℝ, 128 ≤ x → Z c x - Z c (x+1) ≤ (L x - 2/x^5) * Z p (x+1))
    (x : ℝ) (hx : 128 ≤ x) :
    D p c x - D p c (x+1) ≤ Real.log x / x^k := by
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (Real.log_nonneg (by linarith : 1 ≤ x))
  have h₂ := mul_le_mul_of_nonneg_right (log_step x hx).1 (hp (x+1) (by linarith))
  unfold D
  rw [show Real.log x / x^k = Real.log x * (1/x^k) by ring]
  linarith only [h₁,h₂,hc x hx]

private lemma upper {k : ℕ} {p c : ℝ → ℝ}
    (hp : ∀ x, 0 < x → 0 ≤ Z p x)
    (hz : ∀ x : ℝ, 128 ≤ x → 1/x^k ≤ Z p x - Z p (x+1))
    (hc : ∀ x : ℝ, 128 ≤ x → (L x + 2/x^5) * Z p (x+1) ≤ Z c x - Z c (x+1))
    (x : ℝ) (hx : 128 ≤ x) :
    Real.log x / x^k ≤ D p c x - D p c (x+1) := by
  have h₁ := mul_le_mul_of_nonneg_left (hz x hx) (Real.log_nonneg (by linarith : 1 ≤ x))
  have h₂ := mul_le_mul_of_nonneg_right (log_step x hx).2 (hp (x+1) (by linarith))
  unfold D
  rw [show Real.log x / x^k = Real.log x * (1/x^k) by ring]
  linarith only [h₁,h₂,hc x hx]

private lemma log128 : Real.log 128 = 7 * Real.log 2 := by
  rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
  norm_num

private def p2 (t : ℝ) := 1 + t/2 + (4999/30000) * t^2
private def q2 (t : ℝ) := 1 + t/2 + (1667/10000) * t^2
private def r2 (t : ℝ) := 1 - (1001/12000) * t^2
private def s2 (t : ℝ) := 1 - (333/4000) * t^2

private lemma z2lo (x : ℝ) (hx : 128 ≤ x) :
    Z p2 x - Z p2 (x+1) ≤ 1 / x^2 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z2hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^2 ≤ Z q2 x - Z q2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2lo (x : ℝ) (hx : 128 ≤ x) :
    Z r2 x - Z r2 (x+1) ≤ (L x - 2/x^5) * Z p2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p2 r2 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c2hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q2 (x+1) ≤ Z s2 x - Z s2 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q2 s2 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z2 :
    0.00784309703 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^2) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^2) ≤ 0.00784309707 := by
  have h := enclose (f := fun x => 1/x^2)
    (zlim (p := p2) (by unfold p2; fun_prop))
    (zlim (p := q2) (by unfold q2; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z2lo z2hi
  exact ⟨le_trans (by norm_num [Z,p2]) h.1, h.2.trans (by norm_num [Z,q2])⟩

theorem d2 :
    0.04586740438 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^2) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^2) ≤ 0.04586740465 := by
  have h := enclose (f := fun x => Real.log x / x^2)
    (dlim (p := p2) (c := r2) (by unfold p2; fun_prop) (by unfold r2; fun_prop))
    (dlim (p := q2) (c := s2) (by unfold q2; fun_prop) (by unfold s2; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p2; positivity) z2lo c2lo)
    (upper (fun x hx => by unfold Z q2; positivity) z2hi c2hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p2,r2,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q2,s2,log128]
    linarith only [Real.log_two_lt_d9]

private def p3 (t : ℝ) := t/2 + t^2/2 + (249/1000) * t^3
private def q3 (t : ℝ) := t/2 + t^2/2 + (251/1000) * t^3
private def r3 (t : ℝ) := t/4 - (253/3000) * t^3
private def s3 (t : ℝ) := t/4 - (247/3000) * t^3

private lemma z3lo (x : ℝ) (hx : 128 ≤ x) :
    Z p3 x - Z p3 (x+1) ≤ 1 / x^3 := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma z3hi (x : ℝ) (hx : 128 ≤ x) :
    1 / x^3 ≤ Z q3 x - Z q3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q3
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c3lo (x : ℝ) (hx : 128 ≤ x) :
    Z r3 x - Z r3 (x+1) ≤ (L x - 2/x^5) * Z p3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z p3 r3 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

private lemma c3hi (x : ℝ) (hx : 128 ≤ x) :
    (L x + 2/x^5) * Z q3 (x+1) ≤ Z s3 x - Z s3 (x+1) := by
  apply sub_nonneg.mp
  have hx0 : 0 < x := by linarith
  unfold Z q3 s3 L
  field_simp
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hx
  ring_nf
  positivity

theorem z3 :
    0.00003075692 ≤ (∑' n : ℕ, 1 / ((n:ℝ)+128)^3) ∧
    (∑' n : ℕ, 1 / ((n:ℝ)+128)^3) ≤ 0.00003075694 := by
  have h := enclose (f := fun x => 1/x^3)
    (zlim (p := p3) (by unfold p3; fun_prop))
    (zlim (p := q3) (by unfold q3; fun_prop))
    (fun x hx => by
      have : 0 < x := by linarith
      positivity)
    z3lo z3hi
  exact ⟨le_trans (by norm_num [Z,p3]) h.1, h.2.trans (by norm_num [Z,q3])⟩

theorem d3 :
    0.00016449200 ≤ (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^3) ∧
    (∑' n : ℕ, Real.log ((n:ℝ)+128) / ((n:ℝ)+128)^3) ≤ 0.00016449205 := by
  have h := enclose (f := fun x => Real.log x / x^3)
    (dlim (p := p3) (c := r3) (by unfold p3; fun_prop) (by unfold r3; fun_prop))
    (dlim (p := q3) (c := s3) (by unfold q3; fun_prop) (by unfold s3; fun_prop))
    (fun x hx => div_nonneg (Real.log_nonneg (by linarith)) (pow_nonneg (by linarith) _))
    (lower (fun x hx => by unfold Z p3; positivity) z3lo c3lo)
    (upper (fun x hx => by unfold Z q3; positivity) z3hi c3hi)
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · norm_num [D,Z,p3,r3,log128]
    linarith only [Real.log_two_gt_d9]
  · norm_num [D,Z,q3,s3,log128]
    linarith only [Real.log_two_lt_d9]

end ATail
end

namespace AGamma

open Filter Topology

private noncomputable def adjust (x : ℝ) := 1/(2*x) - 1/(12*x^2)
private noncomputable def error (x : ℝ) := 1/(48*x^4)
private noncomputable def upper (n : ℕ) := (harmonic n : ℝ) - Real.log n - adjust n
private noncomputable def lower (n : ℕ) := upper n - error n

/-- Two terms of the odd logarithm series suffice after taking a first difference. -/
private lemma log_bounds {x : ℝ} (hx : 0 < x) :
    2 * (1/(2*x+1) + (1/(2*x+1))^3/3) ≤ Real.log (x+1) - Real.log x ∧
    Real.log (x+1) - Real.log x ≤ 2 * (1/(2*x+1) + (1/(2*x+1))^3/3)
      + 1/(2*x*(x+1)*(2*x+1)^3) := by
  let t := 1/(2*x+1)
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t < 1 := by
    unfold t
    exact (div_lt_one (by positivity)).mpr (by linarith)
  have hl := Real.sum_range_le_log_div ht.le ht1 2
  have hu := Real.sum_range_sub_log_div_le (by rwa [abs_of_pos ht] : |t| < 1) 2
  have e : (1+t)/(1-t) = (x+1)/x := by
    rw [div_eq_div_iff (sub_pos.mpr ht1).ne' hx.ne']
    unfold t
    field_simp
    ring
  rw [e, Real.log_div (by positivity) hx.ne'] at hl hu
  rw [abs_of_pos ht] at hu
  norm_num [Finset.sum_range_succ] at hl hu
  have hne : 0 < 1-t^2 := by nlinarith
  have he : 2 * (t^5/(1-t^2)) = 1/(2*x*(x+1)*(2*x+1)^3) := by
    rw [← mul_div_assoc, div_eq_div_iff hne.ne' (by positivity)]
    unfold t
    field_simp
    ring
  change 2 * (t + t^3/3) ≤ _ ∧ _ ≤ 2 * (t + t^3/3) + _
  constructor
  · linarith only [hl]
  · linarith only [he,(abs_le.mp hu).2]

set_option maxHeartbeats 1000000 in
private lemma step {n : ℕ} (hn : 1 ≤ n) :
    upper (n+1) ≤ upper n ∧ lower n ≤ lower (n+1) := by
  let x := (n : ℝ)
  have hx : 0 < x := by unfold x; exact_mod_cast (show 0 < n from hn)
  let c := 2 * (1/(2*x+1) + (1/(2*x+1))^3/3)
  let d := 1/(2*x*(x+1)*(2*x+1)^3)
  have hlog : c ≤ Real.log (x+1) - Real.log x ∧ Real.log (x+1) - Real.log x ≤ c+d :=
    log_bounds hx
  have hu : 0 ≤ c - 1/(x+1) - adjust x + adjust (x+1) := by
    have he : c - 1/(x+1) - adjust x + adjust (x+1) =
        (2*x^2 + 2*x + 1)/(12*x^2*(x+1)^2*(2*x+1)^3) := by
      unfold c adjust
      field_simp
      ring
    rw [he]
    positivity
  have hl : 0 ≤ error x - error (x+1) - (c + d - 1/(x+1) - adjust x + adjust (x+1)) := by
    have he : error x - error (x+1) - (c + d - 1/(x+1) - adjust x + adjust (x+1)) =
        (28*x^4 + 56*x^3 + 38*x^2 + 10*x + 1)/(48*x^4*(x+1)^4*(2*x+1)^3) := by
      unfold c d adjust error
      field_simp
      ring
    rw [he]
    positivity
  have ha : upper (n+1) = (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) := by
    unfold upper x
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_add_one, one_div]
  unfold lower
  rw [ha, Nat.cast_add_one]
  change (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) ≤
    (harmonic n : ℝ) - Real.log x - adjust x ∧
    (harmonic n : ℝ) - Real.log x - adjust x - error x ≤
      (harmonic n : ℝ) + 1/(x+1) - Real.log (x+1) - adjust (x+1) - error (x+1)
  exact ⟨by linarith only [hu,hlog.1], by linarith only [hl,hlog.2]⟩

private lemma bracket {k : ℕ} (hk : 1 ≤ k) :
    lower k ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ upper k := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => (n:ℝ)^2) atTop atTop := by
    simpa only [sq] using h.atTop_mul_atTop₀ h
  have h4 : Tendsto (fun n : ℕ => (n:ℝ)^4) atTop atTop := by
    simpa only [← pow_add] using h2.atTop_mul_atTop₀ h2
  have hu : Tendsto upper atTop (𝓝 Real.eulerMascheroniConstant) := by
    have ha := (h.const_mul_atTop (by norm_num : (0:ℝ) < 2)).const_div_atTop 1
    have hb := (h2.const_mul_atTop (by norm_num : (0:ℝ) < 12)).const_div_atTop 1
    simpa only [sub_zero] using! Real.tendsto_harmonic_sub_log.sub (ha.sub hb)
  have hl : Tendsto lower atTop (𝓝 Real.eulerMascheroniConstant) := by
    have hc := (h4.const_mul_atTop (by norm_num : (0:ℝ) < 48)).const_div_atTop 1
    simpa only [sub_zero] using! hu.sub hc
  have hlm : MonotoneOn lower {n | 1 ≤ n} :=
    monotoneOn_nat_Ici_of_le_succ (fun _ hn => (step hn).2)
  have hum : AntitoneOn upper {n | 1 ≤ n} :=
    antitoneOn_nat_Ici_of_succ_le (fun _ hn => (step hn).1)
  exact ⟨ge_of_tendsto hl ((eventually_ge_atTop k).mono fun _ hn => hlm hk (hk.trans hn) hn),
    le_of_tendsto hu ((eventually_ge_atTop k).mono fun _ hn => hum hk (hk.trans hn) hn)⟩

set_option maxHeartbeats 1000000 in
theorem bounds :
    0.57721566 ≤ Real.eulerMascheroniConstant ∧ Real.eulerMascheroniConstant ≤ 0.57721567 := by
  have hh : (harmonic 64 : ℝ) = 623171679694215690971693339/131362987122535807501262400 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hlog : Real.log (64:ℝ) = 6 * Real.log 2 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num
  obtain ⟨hl,hu⟩ := bracket (by decide : 1 ≤ (64:ℕ))
  unfold lower upper adjust error at hl
  unfold upper adjust at hu
  push_cast at hl hu
  rw [hh,hlog] at hl hu
  exact ⟨by linarith only [hl,Real.log_two_lt_d9], by linarith only [hu,Real.log_two_gt_d9]⟩

end AGamma

namespace APrime
open AFinite Finset LL_S106SplitDecomp93

theorem splitZ (k : ℕ) (hk : 2 ≤ k) :
    Z k = (invSum k : ℝ) + ∑' n : ℕ, 1/((n:ℝ)+128)^k := by
  rw [inv_cast]
  simpa only [Z,Nat.cast_add,Nat.cast_ofNat] using
    ((summable_Z k hk).sum_add_tsum_nat_add 128).symm

theorem splitD (k : ℕ) (hk : 2 ≤ k) :
    D k = (∑ n ∈ range 128, Real.log n/(n:ℝ)^k) +
        ∑' n : ℕ, Real.log ((n:ℝ)+128)/((n:ℝ)+128)^k := by
  simpa only [D,Nat.cast_add,Nat.cast_ofNat] using
    ((summable_D k hk).sum_add_tsum_nat_add 128).symm

theorem twoZ : 1.644934066 ≤ Z 2 ∧ Z 2 ≤ 1.644934068 := by
  rw [splitZ 2 le_rfl]
  have h := Rat.cast_le (K:=ℝ) |>.mpr ztwo.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr ztwo.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z2.1,ATail.z2.2]

theorem threeZ : 1.202056902 ≤ Z 3 ∧ Z 3 ≤ 1.202056904 := by
  rw [splitZ 3 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr zthree.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr zthree.2
  norm_num at h j
  constructor <;> linarith only [h,j,ATail.z3.1,ATail.z3.2]

theorem twoD : 0.937548253 ≤ D 2 ∧ D 2 ≤ 0.937548256 := by
  rw [splitD 2 le_rfl]
  have h := Rat.cast_le (K:=ℝ) |>.mpr dtwo.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr dtwo.2
  norm_num at h j
  constructor <;> linarith only [h,j,(log_compare 2).1,(log_compare 2).2,ATail.d2.1,ATail.d2.2]

theorem threeD : 0.198126241 ≤ D 3 ∧ D 3 ≤ 0.198126244 := by
  rw [splitD 3 (by decide)]
  have h := Rat.cast_le (K:=ℝ) |>.mpr dthree.1
  have j := Rat.cast_le (K:=ℝ) |>.mpr dthree.2
  norm_num at h j
  constructor <;> linarith only [h,j,(log_compare 3).1,(log_compare 3).2,ATail.d3.1,ATail.d3.2]

theorem twoF : 0.569960991 ≤ F 2 ∧ F 2 ≤ 0.569960995 := by
  have hp : 0 < Z 2 := by linarith [twoZ.1]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [identity 2 le_rfl,twoD.1,twoD.2,twoZ.1,twoZ.2]

theorem threeF : 0.164822680 ≤ F 3 ∧ F 3 ≤ 0.164822684 := by
  have hp : 0 < Z 3 := by linarith [threeZ.1]
  constructor <;> apply le_of_mul_le_mul_left _ hp <;>
    linarith only [identity 3 (by decide),threeD.1,threeD.2,threeZ.1,threeZ.2]

-- Extract the p^(-2) and p^(-3) contributions with all their multiples.
-- The remaining prime sum has a fifth-power denominator.
lemma A0_eq : A0 = F 2 + F 3 + ∑' p, rem p := by
  have h₂ := summable_F 2 le_rfl
  have h₃ := summable_F 3 (by decide)
  unfold F A0
  rw [← h₂.tsum_add h₃, ← (h₂.add h₃).tsum_add correction.1]
  apply tsum_congr
  intro p
  unfold rem
  split_ifs with hp
  · have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have h1 : 0 < (p:ℝ) - 1 := by linarith
    have h2 : 0 < (p:ℝ)^2 - 1 := by nlinarith
    have h3 : 0 < (p:ℝ)^3 - 1 := by nlinarith [pow_le_pow_left₀ (by norm_num) h 3]
    have hp0 : 0 < (p:ℝ) := by linarith
    field_simp
    ring
  · simp

theorem A0_bounds : 0.755366605 ≤ A0 ∧ A0 ≤ 0.755366639 := by
  rw [A0_eq]
  constructor <;> linarith only [twoF.1,twoF.2,threeF.1,threeF.2,correction.2.1,correction.2.2]

theorem A3_bounds : 6.02347624 ≤ A3 ∧ A3 ≤ 6.02347642 := by
  unfold A3 A1
  constructor <;> linarith only [A0_bounds.1,A0_bounds.2,AGamma.bounds.1,AGamma.bounds.2,
    Real.log_two_gt_d9,Real.log_two_lt_d9]

end APrime

open LL_S106SplitDecomp93

theorem solution : A9 (3 / 2) ≤ (2950889 / 100000 : ℝ) := by
  unfold A9
  rw [← Real.sqrt_eq_rpow]
  have hs : Real.sqrt ((3:ℝ)/2) ≤ 1.224744872 :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  calc
    _ ≤ 4 * 6.02347642 * Real.sqrt ((3:ℝ)/2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left APrime.A3_bounds.2 (by norm_num))
        (Real.sqrt_nonneg _)
    _ ≤ 4 * 6.02347642 * 1.224744872 := by gcongr
    _ ≤ _ := by norm_num

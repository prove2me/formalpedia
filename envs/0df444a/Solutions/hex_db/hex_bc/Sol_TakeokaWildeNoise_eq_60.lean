-- Prove2me | solution 1 for TakeokaWildeNoise.eq_60
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T14:28:40.534808+00:00
-- url     : https://prove2.me/submissions/ddae160c-aed3-43c3-a0ea-fe398d32f1e7

import Mathlib
import Definitions.hex_f2.hex_f3.Def_TakeokaWildeNoise_Divergences
import Definitions.hex_36.hex_4d.Def_TakeokaWildeNoise_Bosonic

open scoped ENNReal

noncomputable section
open TakeokaWildeNoise
open QAlgorithms.RealRegisters (Hilbert)
open scoped ENNReal ComplexConjugate

namespace ThermalVar
abbrev H := Hilbert ℕ
abbrev B := HilbertBasis ℕ ℂ H
def std : B := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)
def e (k : ℕ) : H := lp.single 2 k (1 : ℂ)
lemma std_eq (k : ℕ) : std k = e k := by
  rw [← std.repr_symm_single]
  rfl

def D (p : ℕ → ℝ) : Matrix ℕ ℕ ℂ := fun i j => if i = j then (p i : ℂ) else 0

lemma action (p : ℕ → ℝ) (v : ℕ → ℂ) (k : ℕ) :
    matApply (D p) v k = (p k : ℂ) * v k := by
  simp [matApply, D, ite_mul]

lemma eig (p : ℕ → ℝ) : IsEigenbasis (D p) std p := by
  intro i
  funext k
  rw [action, std_eq]
  by_cases h : k = i <;> simp [e, lp.single_apply, h]

lemma support {p l : ℕ → ℝ} {b : B} (hb : IsEigenbasis (D p) b l)
    (i k : ℕ) (hn : b i k ≠ 0) : p k = l i := by
  have h := congrFun (hb i) k
  rw [action] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ hn h)

lemma row (b : B) (k j : ℕ) :
    HasSum (fun i => b i k * conj (b i j)) (if k = j then (1 : ℂ) else 0) := by
  simpa [e, lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply,
    lp.single_apply, Pi.single_apply, eq_comm] using b.hasSum_inner_mul_inner (e k) (e j)

def w (b : B) (i k : ℕ) := ENNReal.ofReal (‖b i k‖ ^ 2)

lemma mass (c : ℕ → ℂ) (h : HasSum (fun i => c i * conj (c i)) 1) :
    ∑' i, ENNReal.ofReal (‖c i‖ ^ 2) = 1 := by
  have hr : HasSum (fun i => ‖c i‖ ^ 2) 1 := by
    simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
      Complex.one_re] using Complex.hasSum_re h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hr.summable, hr.tsum_eq]
  simp

lemma left (b : B) (i : ℕ) : ∑' k, w b i k = 1 := by
  apply mass (fun k => b i k)
  have h := lp.hasSum_inner (𝕜 := ℂ) (b i) (b i)
  rw [inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one i] at h
  simpa only [RCLike.inner_apply, RCLike.ofReal_one, one_pow] using h

lemma right (b : B) (k : ℕ) : ∑' i, w b i k = 1 := by
  apply mass (fun i => b i k)
  simpa using row b k k

lemma invariant {p l : ℕ → ℝ} {b : B} (hb : IsEigenbasis (D p) b l) (f : ℝ → ℝ) :
    ∑' i, ENNReal.ofReal (f (l i)) = ∑' k, ENNReal.ofReal (f (p k)) := by
  calc
    _ = ∑' i, ∑' k, ENNReal.ofReal (f (l i)) * w b i k := by
      simp_rw [ENNReal.tsum_mul_left, left, mul_one]
    _ = ∑' k, ∑' i, ENNReal.ofReal (f (p k)) * w b i k := by
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun k => tsum_congr fun i => ?_
      by_cases h : b i k = 0
      · simp [w, h]
      · rw [support hb i k h]
    _ = _ := by simp_rw [ENNReal.tsum_mul_left, right, mul_one]

def P (N : ℝ) (k : ℕ) : ℝ := N ^ k / (N + 1) ^ (k + 1)
lemma thermalD (N : ℝ) : thermal N = D (P N) := by
  funext i j
  by_cases h : i = j <;> simp [thermal, D, P, h]

lemma pform (x : ℝ) (k : ℕ) : P x k = (x/(x+1))^k / (x+1) := by
  rw [P, pow_succ, div_pow, div_div]

lemma pinj (x : ℝ) (hx : 0 < x) : Function.Injective (P x) := by
  have hp : 0 < x+1 := by positivity
  have hr : 0 < x/(x+1) := by positivity
  have lt : x/(x+1) < 1 := (div_lt_one hp).mpr (by linarith)
  intro i j h
  rw [pform, pform, div_left_inj' hp.ne'] at h
  exact (pow_right_strictAnti₀ hr lt).injective h

lemma total (b c : B) (j : ℕ) : ∑' i, ENNReal.ofReal (overlap b c i j) = 1 := by
  apply mass (fun i => inner ℂ (b i) (c j))
  have h := b.hasSum_inner_mul_inner (c j) (c j)
  rw [inner_self_eq_norm_sq_to_K, c.orthonormal.norm_eq_one j] at h
  have h1 : HasSum (fun i => inner ℂ (c j) (b i) * inner ℂ (b i) (c j)) 1 := by simpa using h
  refine h1.congr_fun fun i => ?_
  rw [inner_conj_symm, mul_comm]

lemma shared {b c : B} {i j : ℕ} (hn : overlap b c i j ≠ 0) :
    ∃ k, b i k ≠ 0 ∧ c j k ≠ 0 := by
  by_contra! h
  have eq : inner ℂ (b i) (c j) = 0 := by
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (b i) (c j)).tsum_eq]
    apply HasSum.tsum_eq
    refine (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun fun k => ?_
    by_cases e : b i k = 0
    · simp [e]
    · simp [h k e]
  exact hn (by simp [overlap, eq])

lemma transport {x y : ℝ} (hy : 0 < y) {b c : B} {l m : ℕ → ℝ}
    (hb : IsEigenbasis (D (P x)) b l) (hc : IsEigenbasis (D (P y)) c m)
    (f : ℝ → ℝ → ℝ) :
    ∑' ij : ℕ × ℕ, ENNReal.ofReal (overlap b c ij.1 ij.2 * f (l ij.1) (m ij.2)) =
      ∑' k, ENNReal.ofReal (f (P x k) (P y k)) := by
  let g := fun z => f (P x (Function.invFun (P y) z)) z
  have eq (k : ℕ) : g (P y k) = f (P x k) (P y k) := by
    simp [g, Function.leftInverse_invFun (pinj y hy) k]
  rw [ENNReal.tsum_prod (f := fun i j => ENNReal.ofReal (overlap b c i j * f (l i) (m j))), ENNReal.tsum_comm]
  calc
    _ = ∑' j, ∑' i, ENNReal.ofReal (overlap b c i j) * ENNReal.ofReal (g (m j)) := by
      refine tsum_congr fun j => tsum_congr fun i => ?_
      by_cases h : overlap b c i j = 0
      · simp [h]
      obtain ⟨k,hk,hk'⟩ := shared h
      rw [← support hb i k hk, ← support hc j k hk', eq, ENNReal.ofReal_mul (show 0 ≤ overlap b c i j from sq_nonneg _)]
    _ = ∑' j, ENNReal.ofReal (g (m j)) := by simp_rw [ENNReal.tsum_mul_right, total, one_mul]
    _ = _ := by rw [invariant hc g]; simp_rw [eq]

lemma positivePart {ι : Type} {u : ι → ℝ} {v : ℕ → ℝ} (hv : Summable v)
    (he : ∑' i, ENNReal.ofReal (u i) = ∑' k, ENNReal.ofReal (v k)) :
    HasSum (fun i => max (u i) 0) (∑' k, max (v k) 0) := by
  have hs : Summable (fun k => max (v k) 0) :=
    Summable.of_nonneg_of_le (fun k => le_max_right _ _) (fun k =>
      max_le (le_abs_self _) (abs_nonneg _)) hv.abs
  have hf : ∑' i, ENNReal.ofReal (u i) ≠ ⊤ := by
    rw [he]
    have h := ENNReal.ofReal_tsum_of_nonneg (fun k => le_max_right _ _) hs
    have hmax (z : ℝ≥0∞) : max z 0 = z := max_eq_left bot_le
    simp only [ENNReal.ofReal_max, ENNReal.ofReal_zero, hmax] at h
    rw [← h]
    exact ENNReal.ofReal_ne_top
  have h := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (f := fun i => ENNReal.ofReal (u i)) (fun i => ENNReal.ofReal_ne_top), he,
    ENNReal.tsum_toReal_eq (f := fun k => ENNReal.ofReal (v k)) (fun k => ENNReal.ofReal_ne_top)] at h
  simpa only [ENNReal.toReal_ofReal'] using h

lemma signed {ι : Type} {u : ι → ℝ} {v : ℕ → ℝ} (hv : Summable v)
    (he : ∑' i, ENNReal.ofReal (u i) = ∑' k, ENNReal.ofReal (v k))
    (he' : ∑' i, ENNReal.ofReal (-u i) = ∑' k, ENNReal.ofReal (-v k)) :
    ∑' i, u i = ∑' k, v k := by
  have h := (positivePart hv he).sub (positivePart hv.neg he')
  have g := (positivePart (u := v) hv rfl).sub (positivePart (u := -v) hv.neg rfl)
  have eq (x : ℝ) : max x 0 - max (-x) 0 = x := by
    rcases le_total x 0 with hx|hx
    · rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]; ring
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx)]; ring
  simp only [Pi.neg_apply, eq] at h g
  exact h.tsum_eq.trans g.tsum_eq.symm
lemma first (x : ℝ) (hx : 0 ≤ x) :
    HasSum (P x) 1 ∧ HasSum (fun k : ℕ => (k : ℝ) * P x k) x := by
  have hp : 0 < x+1 := by positivity
  have hr : 0 ≤ x/(x+1) := by positivity
  have lt : x/(x+1) < 1 := (div_lt_one hp).mpr (by linarith)
  have e : 1 - x/(x+1) = 1/(x+1) := by field_simp; ring
  have ep (k : ℕ) : P x k = (x/(x+1))^k / (x+1) := by
    rw [P, pow_succ, div_pow, div_div]
  constructor
  · have h := (hasSum_geometric_of_lt_one hr lt).div_const (x+1)
    rw [e, one_div, inv_inv, div_self hp.ne'] at h
    simpa only [funext ep] using h
  · have hn : ‖x/(x+1)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
    have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).div_const (x+1)
    rw [e, show x/(x+1)/(1/(x+1))^2/(x+1) = x by field_simp] at h
    simpa only [ep, mul_div_assoc] using h

lemma second (x : ℝ) (hx : 0 ≤ x) :
    HasSum (fun k : ℕ => (k : ℝ)^2 * P x k) (2*x^2 + x) := by
  have hp : 0 < x+1 := by positivity
  have hr : 0 ≤ x/(x+1) := by positivity
  have lt : x/(x+1) < 1 := (div_lt_one hp).mpr (by linarith)
  have hn : ‖x/(x+1)‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hr]
  have g := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hn).div_const (x+1)
  rw [show 1 - x/(x+1) = 1/(x+1) by field_simp; ring,
      show 1/(1/(x+1))^(2+1)/(x+1) = (x+1)^2 by norm_num; field_simp] at g
  obtain ⟨a,b⟩ := first x hx
  have h := (((g.mul_left 2).sub (b.mul_left 3)).sub (a.mul_left 2))
  rw [show 2*(x+1)^2-3*x-2*1 = 2*x^2+x by ring] at h
  refine h.congr_fun fun k => ?_
  have e : ((k:ℝ)+2)*(k+1) = ((k+2).choose 2 : ℝ)*2 := by
    exact_mod_cast (by simpa using Nat.add_one_mul_choose_eq (k+1) 1 :
      (k+2)*(k+1) = (k+2).choose 2 * 2)
  simp only [pform]
  linear_combination ((x/(x+1))^k / (x+1)) * e

def slope (x y : ℝ) := Real.log ((x/(x+1))*(y/(y+1))⁻¹)
def offset (x y : ℝ) := Real.log (y+1) - Real.log (x+1)
def L (x y : ℝ) := Real.log x - Real.log y

lemma affine (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (k : ℕ) (h : P x k ≠ 0) :
    L (P x k) (P y k) = slope x y * k + offset x y := by
  cases k with
  | zero =>
    simp [L, P, offset]
    ring
  | succ k =>
    have hx' : 0 < x := hx.lt_of_ne (fun he => h (by simp [P, ← he]))
    unfold L slope offset
    rw [pform, pform, Real.log_div (by positivity) (by positivity),
      Real.log_div (show (y/(y+1))^(k+1) ≠ 0 by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv]
    ring

lemma moments (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    HasSum (fun k => P x k * L (P x k) (P y k)) (slope x y * x + offset x y) ∧
    HasSum (fun k => P x k * L (P x k) (P y k)^2)
      (slope x y ^ 2 * (2*x^2+x) + (2*slope x y*offset x y)*x + offset x y ^ 2) := by
  obtain ⟨a,b⟩ := first x hx
  constructor
  · have h := (b.mul_left (slope x y)).add (a.mul_left (offset x y))
    rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    by_cases hz : P x k = 0
    · simp [hz]
    rw [affine x y hx hy k hz]
    ring
  · have h := (((second x hx).mul_left (slope x y ^ 2)).add
      (b.mul_left (2*slope x y*offset x y))).add (a.mul_left (offset x y ^ 2))
    rw [mul_one] at h
    refine h.congr_fun fun k => ?_
    by_cases hz : P x k = 0
    · simp [hz]
    rw [affine x y hx hy k hz]
    ring

lemma evaluate {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) {b c : B} {l m : ℕ → ℝ}
    (hb : IsEigenbasis (D (P x)) b l) (hc : IsEigenbasis (D (P y)) c m) :
    relEntVarOf b l c m = ENNReal.ofReal (x*(x+1)*slope x y ^ 2) := by
  have hs : ¬∃ ij : ℕ × ℕ, 0 < l ij.1 * overlap b c ij.1 ij.2 ∧ m ij.2 = 0 := by
    rintro ⟨⟨i,j⟩,hp,hz⟩
    have hn : overlap b c i j ≠ 0 := fun h => by simp [h] at hp
    obtain ⟨k,_,he⟩ := shared hn
    exact (show 0 < P y k by unfold P; positivity).ne' ((support hc j k he).trans hz)
  obtain ⟨a,d⟩ := moments x y hx hy
  have h1 : ∑' ij : ℕ × ℕ, l ij.1 * overlap b c ij.1 ij.2 * L (l ij.1) (m ij.2) =
      slope x y * x + offset x y := by
    rw [← a.tsum_eq]
    apply signed a.summable
    · simpa only [mul_assoc, mul_left_comm, mul_comm] using
        transport hy hb hc (fun u v => u * L u v)
    · simpa only [mul_neg, mul_assoc, mul_left_comm, mul_comm] using
        transport hy hb hc (fun u v => -(u * L u v))
  have hn (k : ℕ) : 0 ≤ P x k * L (P x k) (P y k)^2 := by unfold P; positivity
  have h2 : ∑' ij : ℕ × ℕ, ENNReal.ofReal
      (l ij.1 * overlap b c ij.1 ij.2 * L (l ij.1) (m ij.2)^2) =
      ENNReal.ofReal (slope x y ^ 2 * (2*x^2+x) + (2*slope x y*offset x y)*x + offset x y ^ 2) := by
    rw [← d.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hn d.summable]
    refine Eq.trans ?_ (transport hy hb hc (fun u v => u * L u v ^ 2))
    refine tsum_congr fun ij => congrArg ENNReal.ofReal ?_
    ring
  have hd : 0 ≤ ∑' k, P x k * L (P x k) (P y k)^2 := tsum_nonneg hn
  rw [d.tsum_eq] at hd
  unfold relEntVarOf
  dsimp only
  unfold L at h1 h2
  rw [if_neg hs, h2, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hd, h1]
  congr 1
  ring

end ThermalVar
open ThermalVar

theorem solution (N₁ N₂ : ℝ) (hN₁ : 0 ≤ N₁) (hN₂ : 0 < N₂) :
    relEntVar (thermal N₁) (thermal N₂) =
      ENNReal.ofReal (N₁ * (N₁ + 1) * Real.log ((N₁ / (N₁ + 1)) * (N₂ / (N₂ + 1))⁻¹) ^ 2) := by
  rw [thermalD, thermalD]
  unfold relEntVar
  apply le_antisymm
  · refine iInf_le_of_le std (iInf_le_of_le (P N₁) (iInf_le_of_le (eig (P N₁))
      (iInf_le_of_le std (iInf_le_of_le (P N₂) (iInf_le_of_le (eig (P N₂)) ?_)))))
    exact (evaluate hN₁ hN₂ (eig (P N₁)) (eig (P N₂))).le
  · exact le_iInf fun b => le_iInf fun l => le_iInf fun hb =>
      le_iInf fun c => le_iInf fun m => le_iInf fun hc => (evaluate hN₁ hN₂ hb hc).ge

end

-- Prove2me | solution 1 for MathlibGap.riemannZeta_fourth_power_afe
-- status  : ACCEPTED   (prove)
-- author  : @domodus
-- created : 2026-11-27T18:38:13.728991+00:00
-- url     : https://prove2.me/submissions/40cc9420-8e03-4a0a-b251-caa7f9fc9c06

import Mathlib
import Theorems.hex_f1.hex_e1.Thm_Zeta23_Analytic_residueTheorem_finset
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_ZetaLeft_norm_sub_one_mul_riemannZeta_le

-- vendored from Solutions.Lib.FourthMoment
section Solutions_Lib_FourthMoment

/-!
Shared definitions for the fourth moment of ζ (Lindelöf milestone 17).

Approximate functional equation (AFE) for `|ζ(1/2+it)|⁴`, with `G(s) = e^{s²}`:

* `gRatio t s = (Γ_ℝ(1/2+s+it) Γ_ℝ(1/2+s−it) / (Γ_ℝ(1/2+it) Γ_ℝ(1/2−it)))²`;
* `Vafe t x = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, parametrised by `s = 1 + iy`;
* `afeTerm t (a, b) = d(a) d(b) (ab)^{-1/2} (b/a)^{it} Vafe t (ab)` for `a, b ≥ 1`, else `0`.

The AFE (`Theorems/Local_M17_afe.lean`) says `|ζ(1/2+it)|⁴ = 2 Σ_{a,b} afeTerm t (a,b) + O(e^{-t})`.
-/

open Complex

namespace P2mLib.FourthMoment

/-- The squared ratio of archimedean factors in the AFE for `|ζ(1/2+it)|⁴`. -/
noncomputable def gRatio (t : ℝ) (s : ℂ) : ℂ :=
  (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
    (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2

/-- The AFE weight `V_t(x) = (1/2πi) ∫_{(1)} e^{s²} gRatio t s x^{-s} ds/s`, with `s = 1 + iy`. -/
noncomputable def Vafe (t x : ℝ) : ℂ :=
  (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) *
    (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)

/-- The AFE term `d(a) d(b) (ab)^{-1/2} (b/a)^{it} V_t(ab)` (zero if `a = 0` or `b = 0`). -/
noncomputable def afeTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      Vafe t ((p.1 : ℝ) * p.2)

/-- The smooth plateau weight: `0` outside `[α, β]`, `1` on `[α + Δ, β − Δ]`. -/
noncomputable def plateau (α β Δ t : ℝ) : ℝ :=
  Real.smoothTransition ((t - α) / Δ) * Real.smoothTransition ((β - t) / Δ)


/-! ### Milestone 17 blueprint definitions (`docs/missions/lindelof-m17.md`, Section 2)

`d = σ₀`, `γ` is Euler's constant, `e(x) = e^{2πix}`. Junk values outside the intended domain
are documented on each definition. -/

open scoped ContDiff

/-- `W̄(u) = (1/2√π) ∫_u^∞ e^{-v²/4} dv`, so `W̄(u) = W(e^u)`. -/
noncomputable def Wbar (u : ℝ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ∫ v in Set.Ioi u, Real.exp (-v ^ 2 / 4)

/-- The `t`-free cutoff `W(y) = (1/2√π) ∫_{log y}^∞ e^{-v²/4} dv = (1/2πi) ∫_{(1)} e^{s²} y^{-s} ds/s`
for `y > 0`. Junk for `y ≤ 0`: `W(y) = W(|y|)` since `Real.log` is even, and `W(0) = 1/2`. -/
noncomputable def Wcut (y : ℝ) : ℝ := Wbar (Real.log y)

/-- Smooth hyperbola weight `ρ(u) = sT(1/2 − log u / (2 log 2))`: `ρ(u) + ρ(1/u) = 1`,
`ρ = 1` on `(0, 1/2]`, `ρ = 0` on `[2, ∞)`. Junk for `u ≤ 0` (`ρ(0) = 1/2`). -/
noncomputable def rho (u : ℝ) : ℝ :=
  Real.smoothTransition (1 / 2 - Real.log u / (2 * Real.log 2))

/-- Ramanujan sum `c_l(h) = Σ_{d ∣ (l,h)} d μ(l/d)`. At `l = 0` it is `0` (`μ 0 = 0`). -/
def ramanujanSum (l h : ℕ) : ℤ :=
  ∑ d ∈ (Nat.gcd l h).divisors, (d : ℤ) * ArithmeticFunction.moebius (l / d)

/-- Shifted divisor main term
`Λ_h(x,y) = Σ_{l≥1} c_l(h) l^{-2} (log x + 2γ − 2 log l)(log y + 2γ − 2 log l)`, for `h ≥ 1`,
`x, y > 0`. The `l = 0` summand is `0` (division by `0`). -/
noncomputable def LambdaH (h : ℕ) (x y : ℝ) : ℝ :=
  ∑' l : ℕ, (ramanujanSum l h : ℝ) / (l : ℝ) ^ 2 *
    (Real.log x + 2 * Real.eulerMascheroniConstant - 2 * Real.log l) *
    (Real.log y + 2 * Real.eulerMascheroniConstant - 2 * Real.log l)

/-- Kloosterman sum `S(m,n;c) = Σ_{x ∈ (ℤ/c)ˣ} e((mx + n x̄)/c)` for `c ≥ 1`, written exactly as in
the platform lemmas `ZMod.norm_kloosterman_sum_pow_four_le` and `ZMod.kloosterman_sum_crt`. -/
noncomputable def kloosterman (m n : ℤ) (c : ℕ) [NeZero c] : ℂ :=
  ∑ x : (ZMod c)ˣ, ZMod.stdAddChar ((m : ZMod c) * (x : ZMod c) + (n : ZMod c) * (x : ZMod c)⁻¹)

/-- Squarefull part `sq(c) = Π_{p² ∣ c} p^{v_p(c)}` (`sq 0 = 1`). -/
def sqPart (c : ℕ) : ℕ :=
  ∏ p ∈ c.primeFactors.filter (fun p => 2 ≤ c.factorization p), p ^ c.factorization p

/-- `κ(c) = 3^{ω(c)/4} sq(c)^{1/4}`, the loss factor in the Kloosterman bound. -/
noncomputable def kappa (c : ℕ) : ℝ :=
  (3 : ℝ) ^ ((c.primeFactors.card : ℝ) / 4) * (sqPart c : ℝ) ^ (1 / 4 : ℝ)

/-- `w` is a weight on `[T, 4T]` at derivative scale `U`: `C^∞`, `supp w ⊆ [T, 4T]`, and
`|w^{(j)}(t)| ≤ K_j U^{-j}` for all `j, t`. -/
def IsWeight (T U : ℝ) (K : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ Function.support w ⊆ Set.Icc T (4 * T) ∧
    ∀ (j : ℕ) (t : ℝ), |iteratedDeriv j w t| ≤ K j / U ^ j

/-- Term of `𝒜_W`: `d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)` (zero if `a = 0` or `b = 0`);
`afeTerm` with `V_t(ab)` replaced by `W(ab/τ²)`, `τ = t/2π`. -/
noncomputable def awTerm (t : ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
      (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
      (Wcut (4 * Real.pi ^ 2 * ((p.1 : ℝ) * p.2) / t ^ 2) : ℂ)

/-- `𝒜_W(t) = Σ_{a,b≥1} d(a) d(b) (ab)^{-1/2} (b/a)^{it} W(4π²ab/t²)`. -/
noncomputable def AW (t : ℝ) : ℂ := ∑' p, awTerm t p

/-- Diagonal `𝒟(t) = Σ_{n≥1} d(n)² n^{-1} W(4π²n²/t²)` (the `n = 0` summand is `0`). -/
noncomputable def Ddiag (t : ℝ) : ℝ :=
  ∑' n : ℕ, ((ArithmeticFunction.sigma 0 n : ℕ) : ℝ) ^ 2 / n *
    Wcut (4 * Real.pi ^ 2 * (n : ℝ) ^ 2 / t ^ 2)

/-- Off-diagonal kernel `(x(x+h))^{-1/2} (1 + h/x)^{iεt} W(4π²x(x+h)/t²)`, for `h ≥ 1`, `ε = ±1`,
`x > 0`. -/
noncomputable def offKernel (h : ℕ) (ε x t : ℝ) : ℂ :=
  1 / (Real.sqrt (x * (x + h)) : ℂ) * ((1 + h / x : ℝ) : ℂ) ^ ((ε * t : ℝ) * I) *
    (Wcut (4 * Real.pi ^ 2 * (x * (x + h)) / t ^ 2) : ℂ)

/-- `F^ε_{w,h}(x) = (x(x+h))^{-1/2} ∫ w(t) (1 + h/x)^{iεt} W(4π²x(x+h)/t²) dt`. -/
noncomputable def Foff (w : ℝ → ℝ) (h : ℕ) (ε x : ℝ) : ℂ :=
  ∫ t : ℝ, (w t : ℂ) * offKernel h ε x t

/-- Term `(h, n)` of `Off(w)`: `d(n) d(n+h) (F^+_{w,h}(n) + F^-_{w,h}(n))`, zero if `h = 0` or
`n = 0`. -/
noncomputable def offTerm (w : ℝ → ℝ) (p : ℕ × ℕ) : ℂ :=
  if p.1 = 0 ∨ p.2 = 0 then 0 else
    ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 (p.2 + p.1) : ℕ) : ℂ) *
      (Foff w p.1 1 p.2 + Foff w p.1 (-1) p.2)

/-- `Off(w) = Σ_{h≥1} Σ_{ε=±} Σ_{n≥1} d(n) d(n+h) F^ε_{w,h}(n)`, summed over pairs `(h, n)`. -/
noncomputable def Off (w : ℝ → ℝ) : ℂ := ∑' p, offTerm w p

/-- Term `h` of `MT_off(w)`: `Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`, zero if `h = 0`. -/
noncomputable def mtOffTerm (w : ℝ → ℝ) (h : ℕ) : ℂ :=
  if h = 0 then 0 else
    ∫ x in Set.Ioi (0 : ℝ), (Foff w h 1 x + Foff w h (-1) x) * (LambdaH h x (x + h) : ℂ)

/-- `MT_off(w) = Σ_{h≥1} Σ_{ε=±} ∫_0^∞ F^ε_{w,h}(x) Λ_h(x, x+h) dx`. -/
noncomputable def MToff (w : ℝ → ℝ) : ℂ := ∑' h, mtOffTerm w h

/-- Statement helper for C4, C5: `I^{ε,e}_h(a,t) = ∫_0^∞ x^{e₁a} (x+h)^{e₂a} (x(x+h))^{-1/2}
(1 + h/x)^{iεt} W(4π²x(x+h)/t²) dx`. -/
noncomputable def mbI (h : ℕ) (ε : ℝ) (e₁ e₂ : ℕ) (a : ℂ) (t : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ ((e₁ : ℂ) * a) * ((x + h : ℝ) : ℂ) ^ ((e₂ : ℂ) * a) *
    offKernel h ε x t

/-- Statement helper for C5: `λ^e_h(a) = Σ_{l≥1} c_l(h) l^{-2} (e^{2γ} l^{-2})^{(e₁+e₂)a}`
(the `l = 0` summand is `0`). -/
noncomputable def lamE (h e₁ e₂ : ℕ) (a : ℂ) : ℂ :=
  ∑' l : ℕ, (ramanujanSum l h : ℂ) / (l : ℂ) ^ 2 *
    ((Real.exp (2 * Real.eulerMascheroniConstant) / (l : ℝ) ^ 2 : ℝ) : ℂ) ^
      (((e₁ + e₂ : ℕ) : ℂ) * a)

/-- Statement helper for C6: `Φ_H(t) = Σ_{1≤h≤H} Σ_{ε=±} ∫_0^∞ (x(x+h))^{-1/2} (1+h/x)^{iεt}
W(4π²x(x+h)/t²) Λ_h(x, x+h) dx`. -/
noncomputable def PhiOff (H t : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∫ x in Set.Ioi (0 : ℝ),
    (offKernel h 1 x t + offKernel h (-1) x t) * (LambdaH h x (x + h) : ℂ)

/-- Dyadic partition (A8(a)): `ψ_k(t) = η(t/2^{k+1}) − η(t/2^k)` with `η(t) = sT(2 − t)`. -/
noncomputable def dyadicPsi (k : ℕ) (t : ℝ) : ℝ :=
  Real.smoothTransition (2 - t / 2 ^ (k + 1)) - Real.smoothTransition (2 - t / 2 ^ k)

end P2mLib.FourthMoment

end Solutions_Lib_FourthMoment

-- vendored from Solutions.Lib.M17.afe
section Solutions_Lib_M17_afe

/-!
Approximate functional equation for `|ζ(1/2+it)|⁴` (Lindelöf milestone 17).

With `Λ = completedRiemannZeta`, `Z t s = Λ(½+s+it)² Λ(½+s−it)²` and `F t s = Z t s e^{s²}/s`,
the rectangle `[-1,1] × [-T,T]` is cut into horizontal strips. Strips without poles contribute `0`,
the strip around `0` contributes `2πi Z t 0` (simple pole), and the strips around height `±t`
(double poles at `±½ ± it`) are bounded directly by `e^{-t²}` times a polynomial. Letting `T → ∞`
and using `F t (-s) = -F t s` gives `2i ∫ F t (1+iy) dy = 2πi Z t 0 + O(e^{-t²+O(t)})`. On `Re s = 1`
the Dirichlet series of `ζ²` turns the integral into `Σ afeTerm`.
-/

open Complex P2mLib.FourthMoment MeasureTheory Filter Topology Set

namespace AFE17

/-- `Z t s = Λ(½+s+it)² Λ(½+s−it)²`. -/
noncomputable def Z (t : ℝ) (s : ℂ) : ℂ :=
  completedRiemannZeta (1 / 2 + s + t * I) ^ 2 * completedRiemannZeta (1 / 2 + s - t * I) ^ 2

/-- The AFE integrand `Z t s e^{s²} / s`. -/
noncomputable def F (t : ℝ) (s : ℂ) : ℂ := Z t s * cexp (s ^ 2) / s

/-- Boundary integral of `f` over the rectangle `[-1,1] × [a,b]` (counterclockwise). -/
noncomputable def B (f : ℂ → ℂ) (a b : ℝ) : ℂ :=
  (∫ x in (-1 : ℝ)..1, f (x + a * I)) - (∫ x in (-1 : ℝ)..1, f (x + b * I)) +
    I * (∫ y in a..b, f (1 + y * I)) - I * (∫ y in a..b, f (-1 + y * I))

/-- `(Γ_ℝ(½+it) Γ_ℝ(½−it))²`, the normalisation turning `Z` into `ζ`'s. -/
noncomputable def D (t : ℝ) : ℂ := (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I)) ^ 2

/-! ### Symmetry and holomorphy -/

lemma Z_neg (t : ℝ) (s : ℂ) : Z t (-s) = Z t s := by
  have h1 : (1 / 2 + -s + t * I) = 1 - (1 / 2 + s - t * I) := by ring
  have h2 : (1 / 2 + -s - t * I) = 1 - (1 / 2 + s + t * I) := by ring
  simp only [Z]
  rw [h1, h2, completedRiemannZeta_one_sub, completedRiemannZeta_one_sub]; ring

lemma F_neg (t : ℝ) (s : ℂ) : F t (-s) = -F t s := by
  simp only [F, Z_neg, neg_sq, div_neg]

lemma Z_diff {t : ℝ} {s : ℂ} (h1 : 1 / 2 + s + t * I ≠ 0) (h1' : 1 / 2 + s + t * I ≠ 1)
    (h2 : 1 / 2 + s - t * I ≠ 0) (h2' : 1 / 2 + s - t * I ≠ 1) : DifferentiableAt ℂ (Z t) s := by
  have hA : DifferentiableAt ℂ (fun s => completedRiemannZeta (1 / 2 + s + t * I)) s :=
    (differentiableAt_completedZeta h1 h1').comp s (f := fun s : ℂ => 1 / 2 + s + t * I) (by fun_prop)
  have hB : DifferentiableAt ℂ (fun s => completedRiemannZeta (1 / 2 + s - t * I)) s :=
    (differentiableAt_completedZeta h2 h2').comp s (f := fun s : ℂ => 1 / 2 + s - t * I) (by fun_prop)
  exact (hA.pow 2).mul (hB.pow 2)

lemma F_diff {t : ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : 1 / 2 + s + t * I ≠ 0) (h1' : 1 / 2 + s + t * I ≠ 1)
    (h2 : 1 / 2 + s - t * I ≠ 0) (h2' : 1 / 2 + s - t * I ≠ 1) : DifferentiableAt ℂ (F t) s := by
  have hA : DifferentiableAt ℂ (fun s => completedRiemannZeta (1 / 2 + s + t * I)) s :=
    (differentiableAt_completedZeta h1 h1').comp s (f := fun s : ℂ => 1 / 2 + s + t * I) (by fun_prop)
  have hB : DifferentiableAt ℂ (fun s => completedRiemannZeta (1 / 2 + s - t * I)) s :=
    (differentiableAt_completedZeta h2 h2').comp s (f := fun s : ℂ => 1 / 2 + s - t * I) (by fun_prop)
  change DifferentiableAt ℂ (fun s => (completedRiemannZeta (1 / 2 + s + t * I) ^ 2 *
    completedRiemannZeta (1 / 2 + s - t * I) ^ 2) * cexp (s ^ 2) / s) s
  exact (((hA.pow 2).mul (hB.pow 2)).mul ((differentiableAt_id.pow 2).cexp)).div differentiableAt_id h0

lemma ne_of_im_ne {z c : ℂ} (hc : c.im = 0) (h : z.im ≠ 0) : z ≠ c := by
  rintro rfl; exact h hc

lemma ne_of_re_ne {z c : ℂ} (h : z.re ≠ c.re) : z ≠ c := by
  rintro rfl; exact h rfl

lemma F_diff_im {t : ℝ} {s : ℂ} (h0 : s ≠ 0) (h1 : s.im + t ≠ 0) (h2 : s.im - t ≠ 0) :
    DifferentiableAt ℂ (F t) s := by
  have e1 : (1 / 2 + s + t * I).im ≠ 0 := by simpa using h1
  have e2 : (1 / 2 + s - t * I).im ≠ 0 := by simpa using h2
  exact F_diff h0 (ne_of_im_ne (by simp) e1) (ne_of_im_ne (by simp) e1)
    (ne_of_im_ne (by simp) e2) (ne_of_im_ne (by simp) e2)

lemma F_diff_re {t : ℝ} {s : ℂ} (h : s.re = 1 ∨ s.re = -1) : DifferentiableAt ℂ (F t) s := by
  have hr1 : (1 / 2 + s + t * I).re = 1 / 2 + s.re := by simp
  have hr2 : (1 / 2 + s - t * I).re = 1 / 2 + s.re := by simp
  refine F_diff (ne_of_re_ne ?_) (ne_of_re_ne ?_) (ne_of_re_ne ?_) (ne_of_re_ne ?_) (ne_of_re_ne ?_)
  all_goals simp only [hr1, hr2, zero_re, one_re]
  all_goals rcases h with h | h <;> rw [h] <;> norm_num

lemma F_cont_right (t : ℝ) : Continuous fun y : ℝ => F t (1 + y * I) := by
  rw [continuous_iff_continuousAt]; intro y
  exact ContinuousAt.comp (g := F t) (f := fun y : ℝ => 1 + y * I) (x := y)
    (F_diff_re (t := t) (s := 1 + y * I) (by simp)).continuousAt (by fun_prop)

lemma F_cont_left (t : ℝ) : Continuous fun y : ℝ => F t (-1 + y * I) := by
  rw [continuous_iff_continuousAt]; intro y
  exact ContinuousAt.comp (g := F t) (f := fun y : ℝ => -1 + y * I) (x := y)
    (F_diff_re (t := t) (s := -1 + y * I) (by simp)).continuousAt (by fun_prop)

/-! ### Rectangle integrals -/

lemma B_add {f : ℂ → ℂ} (h1 : Continuous fun y : ℝ => f (1 + y * I))
    (h2 : Continuous fun y : ℝ => f (-1 + y * I)) (a b c : ℝ) :
    B f a b + B f b c = B f a c := by
  simp only [B]
  rw [← intervalIntegral.integral_add_adjacent_intervals (h1.intervalIntegrable a b)
      (h1.intervalIntegrable b c),
    ← intervalIntegral.integral_add_adjacent_intervals (h2.intervalIntegrable a b)
      (h2.intervalIntegrable b c)]
  ring

lemma B_zero {f : ℂ → ℂ} {a b : ℝ}
    (hd : ∀ s : ℂ, s.re ∈ Icc (-1) 1 → s.im ∈ uIcc a b → DifferentiableAt ℂ f s) : B f a b = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiableOn f (-1 + a * I) (1 + b * I) ?_
  · simpa [B, smul_eq_mul] using this
  · intro s hs
    rw [mem_reProdIm] at hs
    simp only [add_re, neg_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, neg_im, one_im, mul_im, zero_add, neg_zero] at hs
    refine (hd s ?_ hs.2).differentiableWithinAt
    rw [uIcc_of_le (by norm_num)] at hs; exact hs.1

lemma B_norm_le {f : ℂ → ℂ} {a b M : ℝ} (hab : a ≤ b)
    (hM : ∀ s : ℂ, s.re ∈ Icc (-1) 1 → s.im ∈ Icc a b →
      (s.re = 1 ∨ s.re = -1 ∨ s.im = a ∨ s.im = b) → ‖f s‖ ≤ M) :
    ‖B f a b‖ ≤ (4 + 2 * (b - a)) * M := by
  have hH : ∀ c, c = a ∨ c = b → ‖∫ x in (-1 : ℝ)..1, f (x + c * I)‖ ≤ M * |1 - (-1)| := by
    intro c hc
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => hM _ ?_ ?_ ?_)
    · rw [uIoc_of_le (by norm_num)] at hx; simpa using ⟨hx.1.le, hx.2⟩
    · rcases hc with rfl | rfl <;> simp [hab]
    · rcases hc with rfl | rfl <;> simp
  have hV : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ‖∫ y in a..b, f (σ + y * I)‖ ≤ M * |b - a| := by
    intro σ hσ
    refine intervalIntegral.norm_integral_le_of_norm_le_const (fun y hy => hM _ ?_ ?_ ?_)
    · rcases hσ with rfl | rfl <;> simp
    · rw [uIoc_of_le hab] at hy; simpa using ⟨hy.1.le, hy.2⟩
    · rcases hσ with rfl | rfl <;> simp
  have h1 := hH a (Or.inl rfl)
  have h2 := hH b (Or.inr rfl)
  have h3 := hV 1 (Or.inl rfl)
  have h4 := hV (-1) (Or.inr rfl)
  push_cast at h3 h4
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h3 h4
  norm_num at h1 h2
  simp only [B]
  calc _ ≤ ‖∫ x in (-1 : ℝ)..1, f (x + a * I)‖ + ‖∫ x in (-1 : ℝ)..1, f (x + b * I)‖ +
        ‖I * ∫ y in a..b, f (1 + y * I)‖ + ‖I * ∫ y in a..b, f (-1 + y * I)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ _ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
        linarith

/-- The simple-pole residue theorem, as the one-point case of `residueTheorem_finset`. A2 imports
that theorem, and its rectangle definitions clash with those of
`ResidueTheoremOnRectangleWithSimplePole_prime`, so this module uses it too. -/
lemma residue_simple_pole {f : ℂ → ℂ} {z w p A : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hp : Rectangle z w ∈ 𝓝 p) (hf : HolomorphicOn f (Rectangle z w \ {p}))
    (near : (f - fun s => A / (s - p)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    RectangleIntegral' f z w = A := by
  simpa using Zeta23.Analytic.residueTheorem_finset hre him {p} (fun _ => A) (by simpa using hp)
    (by simpa using hf) (by simpa using near)

lemma B_pole {t : ℝ} (ht : 1 ≤ t) : B (F t) (-1 / 2) (1 / 2) = 2 * Real.pi * I * Z t 0 := by
  set z : ℂ := -1 - I / 2 with hz
  set w : ℂ := 1 + I / 2 with hw
  have hzr : z.re = -1 := by simp [hz]
  have hzi : z.im = -1 / 2 := by simp [hz]; norm_num
  have hwr : w.re = 1 := by simp [hw]
  have hwi : w.im = 1 / 2 := by simp [hw]
  have hrect : ∀ u : ℂ, u ∈ Rectangle z w ↔ u.re ∈ Icc (-1 : ℝ) 1 ∧ u.im ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro u
    rw [Rectangle, mem_reProdIm, hzr, hzi, hwr, hwi, uIcc_of_le (by norm_num),
      uIcc_of_le (by norm_num)]
  have hnhds : Rectangle z w ∈ 𝓝 (0 : ℂ) := by
    refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0:ℝ) < 1 / 2))
      (fun u hu => ?_)
    rw [Metric.mem_ball, dist_zero_right] at hu
    have h1 := abs_re_le_norm u
    have h2 := abs_im_le_norm u
    rw [hrect]
    exact ⟨⟨by linarith [neg_abs_le u.re], by linarith [le_abs_self u.re]⟩,
      ⟨by linarith [neg_abs_le u.im], by linarith [le_abs_self u.im]⟩⟩
  have hholo : HolomorphicOn (F t) (Rectangle z w \ {0}) := by
    intro u hu
    obtain ⟨hu, hu0⟩ := hu
    rw [hrect] at hu
    have e1 : (1 / 2 + u + t * I).im ≠ 0 := by simp; linarith [hu.2.1]
    have e2 : (1 / 2 + u - t * I).im ≠ 0 := by simp; linarith [hu.2.2]
    exact (F_diff hu0 (ne_of_im_ne (by simp) e1) (ne_of_im_ne (by simp) e1)
      (ne_of_im_ne (by simp) e2) (ne_of_im_ne (by simp) e2)).differentiableWithinAt
  have hnear : (F t - fun s => Z t 0 / (s - 0)) =O[𝓝[≠] 0] (1 : ℂ → ℂ) := by
    set h : ℂ → ℂ := fun s => Z t s * cexp (s ^ 2) with hh
    have hd : DifferentiableAt ℂ h 0 := by
      have e1 : (1 / 2 + 0 + t * I : ℂ).im ≠ 0 := by simp; linarith
      have e2 : (1 / 2 + 0 - t * I : ℂ).im ≠ 0 := by simp; linarith
      exact (Z_diff (ne_of_im_ne (by simp) e1) (ne_of_im_ne (by simp) e1)
        (ne_of_im_ne (by simp) e2) (ne_of_im_ne (by simp) e2)).mul (by fun_prop)
    have hO : dslope h 0 =O[𝓝[≠] 0] (fun _ => (1 : ℂ)) :=
      ((continuousAt_dslope_same.2 hd).tendsto.isBigO_one ℂ).mono nhdsWithin_le_nhds
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs0 : s ≠ 0 := hs
    rw [dslope_of_ne _ hs0, slope_def_field]
    simp only [Pi.sub_apply, F, hh, sub_zero]
    field_simp
    simp
  have hres := residue_simple_pole (f := F t) (z := z) (w := w) (p := 0)
    (A := Z t 0) (by rw [hzr, hwr]; norm_num) (by rw [hzi, hwi]; norm_num) hnhds hholo hnear
  have hRI : RectangleIntegral (F t) z w = B (F t) (-1 / 2) (1 / 2) := by
    simp only [RectangleIntegral, HIntegral, VIntegral, B, hzr, hzi, hwr, hwi, smul_eq_mul]
    push_cast; ring
  rw [← hRI]
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  simp only [RectangleIntegral'] at hres
  rw [smul_eq_mul] at hres
  field_simp at hres
  linear_combination hres

/-! ### Gamma bounds -/

lemma norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  simp only [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < x from hx), sub_re, one_re]

lemma norm_Gammaℝ_le {u : ℂ} (hu : 0 < u.re) : ‖Gammaℝ u‖ ≤ Real.Gamma (u.re / 2) := by
  rw [Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  have h1 : Real.pi ^ (-u / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have h2 : ‖Gamma (u / 2)‖ ≤ Real.Gamma (u.re / 2) := by
    have := norm_Gamma_le (z := u / 2) (by simp; linarith)
    simpa using this
  calc _ ≤ 1 * Real.Gamma (u.re / 2) := by gcongr
    _ = _ := one_mul _

lemma Gamma_real_bdd : ∃ M : ℝ, ∀ x ∈ Icc (1 / 4 : ℝ) (3 / 4), Real.Gamma x ≤ M := by
  have hc : ContinuousOn Real.Gamma (Icc (1 / 4 : ℝ) (3 / 4)) := by
    intro x hx
    refine (Real.differentiableAt_Gamma (fun m => ?_)).continuousAt.continuousWithinAt
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hx.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨M, fun x hx => (le_abs_self _).trans (hM x hx)⟩

lemma norm_sin_le (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have e : Complex.sin w = (cexp (-w * I) - cexp (w * I)) * I / 2 := rfl
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
  have h1 : ‖cexp (-w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp; exact le_abs_self _
  have h2 : ‖cexp (w * I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp]; apply Real.exp_le_exp.2; simp; exact neg_le_abs _
  have := norm_sub_le (cexp (-w * I)) (cexp (w * I))
  linarith

lemma norm_Gammaℝ_inv_le (t : ℝ) :
    ‖(Gammaℝ (1 / 2 + t * I))⁻¹‖ ≤ Real.Gamma (3 / 4) * Real.exp (Real.pi * |t| / 2) := by
  set z : ℂ := (1 / 2 + t * I) / 2 with hz
  have hzre : z.re = 1 / 4 := by simp [hz]; norm_num
  have hzim : z.im = t / 2 := by simp [hz]
  have hG : Gamma z ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [hzre]; norm_num)
  have hG' : Gamma (1 - z) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [hzre]; norm_num)
  have hrefl := Complex.Gamma_mul_Gamma_one_sub z
  have hsin : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hG hG' hrefl
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hinv : (Gamma z)⁻¹ = Gamma (1 - z) * Complex.sin (Real.pi * z) / Real.pi := by
    rw [eq_div_iff hπ, inv_mul_eq_iff_eq_mul₀ hG, ← mul_assoc, hrefl, div_mul_cancel₀ _ hsin]
  have hΓ1 : ‖Gamma (1 - z)‖ ≤ Real.Gamma (3 / 4) := by
    have := norm_Gamma_le (z := 1 - z) (by simp [hzre]; norm_num)
    have e : (1 - z).re = 3 / 4 := by simp [hzre]; norm_num
    rwa [e] at this
  have hs : ‖Complex.sin (Real.pi * z)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    refine (norm_sin_le _).trans (le_of_eq ?_)
    congr 1
    have : (↑Real.pi * z).im = Real.pi * (t / 2) := by simp [hzim]
    rw [this, abs_mul, abs_of_pos Real.pi_pos, abs_div, abs_two]; ring
  have hpi : (Real.pi ^ (-(1 : ℝ) / 4))⁻¹ ≤ Real.pi := by
    rw [← Real.rpow_neg Real.pi_pos.le]
    calc Real.pi ^ (-(-(1 : ℝ) / 4)) ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by norm_num)
      _ = Real.pi := Real.rpow_one _
  rw [Gammaℝ_def, ← hz, mul_inv, norm_mul, hinv, norm_inv,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_div, norm_mul]
  have e2 : (-(1 / 2 + ↑t * I) / 2 : ℂ).re = -(1 : ℝ) / 4 := by simp; norm_num
  rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hp0 : 0 < Real.pi := Real.pi_pos
  have hq : 0 ≤ (Real.pi ^ (-(1 : ℝ) / 4))⁻¹ := by positivity
  calc (Real.pi ^ (-(1 : ℝ) / 4))⁻¹ * (‖Gamma (1 - z)‖ * ‖Complex.sin (↑Real.pi * z)‖ / Real.pi)
      ≤ Real.pi * (Real.Gamma (3 / 4) * Real.exp (Real.pi * |t| / 2) / Real.pi) := by
        gcongr
    _ = _ := by field_simp

lemma re_half_add (t : ℝ) : (1 / 2 + t * I : ℂ).re = 1 / 2 := by simp

lemma re_half_sub (t : ℝ) : (1 / 2 - t * I : ℂ).re = 1 / 2 := by simp

lemma D_ne_zero (t : ℝ) : D t ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by rw [re_half_add]; norm_num))
    (Gammaℝ_ne_zero_of_re_pos (by rw [re_half_sub]; norm_num)))

lemma norm_D_inv_le (t : ℝ) :
    ‖(D t)⁻¹‖ ≤ Real.Gamma (3 / 4) ^ 4 * Real.exp (2 * Real.pi * |t|) := by
  have h1 := norm_Gammaℝ_inv_le t
  have h2 := norm_Gammaℝ_inv_le (-t)
  rw [abs_neg, norm_inv] at h2
  rw [norm_inv] at h1
  have e : (1 / 2 - t * I : ℂ) = 1 / 2 + ((-t : ℝ) : ℂ) * I := by push_cast; ring
  have hE : Real.exp (2 * Real.pi * |t|) = Real.exp (Real.pi * |t| / 2) ^ 4 := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  calc ‖(D t)⁻¹‖ = ‖Gammaℝ (1 / 2 + t * I)‖⁻¹ ^ 2 * ‖Gammaℝ (1 / 2 + ((-t : ℝ) : ℂ) * I)‖⁻¹ ^ 2 := by
        simp only [D]; rw [e, norm_inv, norm_pow, norm_mul, mul_pow, mul_inv, inv_pow, inv_pow]
    _ ≤ (Real.Gamma (3 / 4) * Real.exp (Real.pi * |t| / 2)) ^ 2 *
          (Real.Gamma (3 / 4) * Real.exp (Real.pi * |t| / 2)) ^ 2 := by gcongr
    _ = _ := by rw [hE]; ring

/-! ### Bounds for `Λ` -/

/-- `Λ = Γ_ℝ ζ` off the pole at `0`. -/
lemma Lambda_eq {u : ℂ} (hu : 0 < u.re) : completedRiemannZeta u = Gammaℝ u * riemannZeta u := by
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  rw [riemannZeta_def_of_ne_zero hu0, mul_div_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos hu)]

lemma Lambda_half_strip : ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, u.re ∈ Icc (1 / 2 : ℝ) (3 / 2) → 1 ≤ |u.im| →
    ‖completedRiemannZeta u‖ ≤ C * (|u.im| + 4) ^ 5 := by
  obtain ⟨C₀, hC₀, hζ⟩ := GlobalTheory.ZetaLeft.norm_sub_one_mul_riemannZeta_le
  obtain ⟨M, hM⟩ := Gamma_real_bdd
  have hM0 : 0 < M := (Real.Gamma_pos_of_pos (by norm_num : (0:ℝ) < 1 / 2)).trans_le
    (hM _ ⟨by norm_num, by norm_num⟩)
  refine ⟨M * C₀, by positivity, fun u hu him => ?_⟩
  have hre : 0 < u.re := by linarith [hu.1]
  have hu1 : u ≠ 1 := ne_of_im_ne (by simp) (by intro h; rw [h] at him; norm_num at him)
  have hn1 : 1 ≤ ‖u - 1‖ := by
    refine him.trans ((abs_im_le_norm _).trans_eq' ?_); simp
  have hnu : ‖u‖ + 2 ≤ |u.im| + 4 := by
    have := Complex.norm_le_abs_re_add_abs_im u
    rw [abs_of_pos hre] at this; linarith [hu.2]
  have hz : ‖riemannZeta u‖ ≤ C₀ * (|u.im| + 4) ^ 5 := by
    have h := hζ u (by linarith [hu.1]) hu1
    rw [norm_mul] at h
    have h0 : 0 ≤ ‖riemannZeta u‖ := norm_nonneg _
    calc ‖riemannZeta u‖ ≤ ‖u - 1‖ * ‖riemannZeta u‖ := le_mul_of_one_le_left h0 hn1
      _ ≤ C₀ * (‖u‖ + 2) ^ 5 := h
      _ ≤ C₀ * (|u.im| + 4) ^ 5 := by gcongr
  have hg : ‖Gammaℝ u‖ ≤ M :=
    (norm_Gammaℝ_le hre).trans (hM _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  rw [Lambda_eq hre, norm_mul, mul_assoc]
  exact mul_le_mul hg hz (norm_nonneg _) hM0.le

lemma Lambda_strip : ∃ C : ℝ, 0 < C ∧ ∀ u : ℂ, u.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) → 1 ≤ |u.im| →
    ‖completedRiemannZeta u‖ ≤ C * (|u.im| + 4) ^ 5 := by
  obtain ⟨C, hC, h⟩ := Lambda_half_strip
  refine ⟨C, hC, fun u hu him => ?_⟩
  rcases le_or_gt (1 / 2) u.re with hr | hr
  · exact h u ⟨hr, hu.2⟩ him
  · rw [← completedRiemannZeta_one_sub]
    have e : |(1 - u).im| = |u.im| := by simp
    rw [← e]
    exact h (1 - u) ⟨by simp; linarith, by simp; linarith [hu.1]⟩ (by rwa [e])

lemma Lambda_K0 : ∃ M : ℝ, 0 < M ∧ ∀ u : ℂ, u.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) → |u.im| ≤ 1 / 2 →
    (|u.im| = 1 / 2 ∨ u.re = -1 / 2 ∨ u.re = 3 / 2) → ‖completedRiemannZeta u‖ ≤ M := by
  set K : Set ℂ := {u | u.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) ∧ |u.im| ≤ 1 / 2 ∧
    (|u.im| = 1 / 2 ∨ u.re = -1 / 2 ∨ u.re = 3 / 2)} with hK
  have hcl : IsClosed K := by
    have c1 : Continuous fun u : ℂ => u.re := continuous_re
    have c2 : Continuous fun u : ℂ => |u.im| := continuous_abs.comp continuous_im
    refine ((isClosed_Icc.preimage c1).inter ((isClosed_le c2 continuous_const).inter
      ((isClosed_eq c2 continuous_const).union ((isClosed_eq c1 continuous_const).union
        (isClosed_eq c1 continuous_const)))))
  have hbd : Bornology.IsBounded K := by
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := 2)).subset (fun u hu => ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    have := Complex.norm_le_abs_re_add_abs_im u
    have h1 : |u.re| ≤ 3 / 2 := abs_le.2 ⟨by linarith [hu.1.1], hu.1.2⟩
    linarith [hu.2.1]
  have hcont : ContinuousOn completedRiemannZeta K := by
    intro u hu
    refine (differentiableAt_completedZeta ?_ ?_).continuousAt.continuousWithinAt
    all_goals
      rcases hu.2.2 with h | h | h
      · refine ne_of_im_ne (by simp) ?_; intro h'; rw [h'] at h; norm_num at h
      · refine ne_of_re_ne ?_; rw [h]; norm_num
      · refine ne_of_re_ne ?_; rw [h]; norm_num
  obtain ⟨M, hM⟩ := (Metric.isCompact_of_isClosed_isBounded hcl hbd).exists_bound_of_continuousOn
    hcont
  refine ⟨max M 1, by positivity, fun u h1 h2 h3 => (hM u ⟨h1, h2, h3⟩).trans (le_max_left _ _)⟩

lemma F_norm (t : ℝ) (s : ℂ) : ‖F t s‖ = ‖completedRiemannZeta (1 / 2 + s + t * I)‖ ^ 2 *
    ‖completedRiemannZeta (1 / 2 + s - t * I)‖ ^ 2 * Real.exp (s.re ^ 2 - s.im ^ 2) / ‖s‖ := by
  simp only [F, Z, norm_div, norm_mul, norm_pow, Complex.norm_exp]
  congr 3
  rw [sq, Complex.mul_re]; ring

/-- On the boundary of the strips around height `±t`. -/
lemma F_edge : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 1 →
    (|s.im - t| ≤ 1 / 2 ∨ |s.im + t| ≤ 1 / 2) →
    (s.re = 1 ∨ s.re = -1 ∨ |s.im - t| = 1 / 2 ∨ |s.im + t| = 1 / 2) →
    ‖F t s‖ ≤ K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) := by
  obtain ⟨C, hC, hΛ⟩ := Lambda_strip
  obtain ⟨M, hM, hK⟩ := Lambda_K0
  refine ⟨2 * (M * (32 * C)) ^ 2 * Real.exp 1, by positivity, fun t ht s hre hnear hbd => ?_⟩
  have hfar : ∀ u : ℂ, u.re ∈ Icc (-1 / 2 : ℝ) (3 / 2) → 2 * t - 1 / 2 ≤ |u.im| →
      |u.im| ≤ 2 * t + 1 / 2 → ‖completedRiemannZeta u‖ ≤ 32 * C * (t + 3) ^ 5 := by
    intro u hu h1 h2
    calc _ ≤ C * (|u.im| + 4) ^ 5 := hΛ u hu (by linarith)
      _ ≤ C * (2 * (t + 3)) ^ 5 := by gcongr; linarith
      _ = _ := by ring
  have hrr1 : (1 / 2 + s + t * I).re = 1 / 2 + s.re := by simp
  have hrr2 : (1 / 2 + s - t * I).re = 1 / 2 + s.re := by simp
  have him1 : (1 / 2 + s + t * I).im = s.im + t := by simp
  have him2 : (1 / 2 + s - t * I).im = s.im - t := by simp
  have hre1 : (1 / 2 + s + t * I).re ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    rw [hrr1]; constructor <;> linarith [hre.1, hre.2]
  have hre2 : (1 / 2 + s - t * I).re ∈ Icc (-1 / 2 : ℝ) (3 / 2) := by
    rw [hrr2]; constructor <;> linarith [hre.1, hre.2]
  have hbd' : (1 / 2 + s.re = 3 / 2 ∨ 1 / 2 + s.re = -1 / 2) ∨
      |s.im - t| = 1 / 2 ∨ |s.im + t| = 1 / 2 := by
    rcases hbd with h | h | h | h
    · left; left; rw [h]; norm_num
    · left; right; rw [h]; norm_num
    · right; left; exact h
    · right; right; exact h
  have hprod : ‖completedRiemannZeta (1 / 2 + s + t * I)‖ * ‖completedRiemannZeta (1 / 2 + s - t * I)‖
      ≤ M * (32 * C * (t + 3) ^ 5) ∧ t - 1 / 2 ≤ |s.im| := by
    rcases hnear with h | h
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      have hn : ‖completedRiemannZeta (1 / 2 + s - t * I)‖ ≤ M := by
        refine hK _ hre2 (by rw [him2]; exact h) ?_
        rw [him2, hrr2]
        rcases hbd' with (h' | h') | h' | h'
        · right; right; exact h'
        · right; left; exact h'
        · left; exact h'
        · exfalso; have := le_abs_self (s.im + t); linarith
      have hf : ‖completedRiemannZeta (1 / 2 + s + t * I)‖ ≤ 32 * C * (t + 3) ^ 5 := by
        refine hfar _ hre1 ?_ ?_ <;> rw [him1, abs_of_pos (by linarith)] <;> linarith
      refine ⟨?_, ?_⟩
      · calc _ ≤ (32 * C * (t + 3) ^ 5) * M := mul_le_mul hf hn (norm_nonneg _) (by positivity)
          _ = _ := by ring
      · rw [abs_of_pos (by linarith)]; linarith
    · obtain ⟨h1, h2⟩ := abs_le.1 h
      have hn : ‖completedRiemannZeta (1 / 2 + s + t * I)‖ ≤ M := by
        refine hK _ hre1 (by rw [him1]; exact h) ?_
        rw [him1, hrr1]
        rcases hbd' with (h' | h') | h' | h'
        · right; right; exact h'
        · right; left; exact h'
        · exfalso; have := neg_abs_le (s.im - t); linarith
        · left; exact h'
      have hf : ‖completedRiemannZeta (1 / 2 + s - t * I)‖ ≤ 32 * C * (t + 3) ^ 5 := by
        refine hfar _ hre2 ?_ ?_ <;> rw [him2, abs_of_neg (by linarith)] <;> linarith
      refine ⟨?_, ?_⟩
      · exact mul_le_mul hn hf (norm_nonneg _) hM.le
      · rw [abs_of_neg (by linarith)]; linarith
  obtain ⟨hprod, hy⟩ := hprod
  have hy2 : (t - 1 / 2) ^ 2 ≤ s.im ^ 2 := by
    rw [← sq_abs s.im]; exact pow_le_pow_left₀ (by linarith) hy 2
  have hx2 : s.re ^ 2 ≤ 1 := by nlinarith [hre.1, hre.2]
  have hs : 1 / 2 ≤ ‖s‖ := by linarith [abs_im_le_norm s]
  rw [F_norm]
  calc _ = (‖completedRiemannZeta (1 / 2 + s + t * I)‖ *
        ‖completedRiemannZeta (1 / 2 + s - t * I)‖) ^ 2 * Real.exp (s.re ^ 2 - s.im ^ 2) / ‖s‖ := by
        ring
    _ ≤ (M * (32 * C * (t + 3) ^ 5)) ^ 2 * Real.exp (1 + -(t - 1 / 2) ^ 2) / (1 / 2) := by
        gcongr
        linarith
    _ = _ := by rw [Real.exp_add]; ring

/-- Far from the poles, on horizontal lines. -/
lemma F_horiz : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t → ∀ s : ℂ, s.re ∈ Icc (-1 : ℝ) 1 →
    t + 1 ≤ |s.im| → ‖F t s‖ ≤ K * (|s.im| + t + 4) ^ 20 * Real.exp (1 - s.im ^ 2) := by
  obtain ⟨C, hC, hΛ⟩ := Lambda_strip
  refine ⟨C ^ 4, by positivity, fun t ht s hre hy => ?_⟩
  have hb : ∀ u : ℂ, u.re = 1 / 2 + s.re → (|u.im| = |s.im + t| ∨ |u.im| = |s.im - t|) →
      ‖completedRiemannZeta u‖ ≤ C * (|s.im| + t + 4) ^ 5 := by
    intro u hu hi
    have h1 : 1 ≤ |u.im| ∧ |u.im| ≤ |s.im| + t := by
      have a1 := abs_add_le s.im t
      have a2 := abs_sub s.im t
      have a3 := abs_sub_abs_le_abs_sub s.im (-t)
      have a4 := abs_sub_abs_le_abs_sub s.im t
      rw [abs_neg, abs_of_pos (by linarith : (0:ℝ) < t), sub_neg_eq_add] at a3
      rw [abs_of_pos (by linarith : (0:ℝ) < t)] at a1 a2 a4
      rcases hi with h | h <;> rw [h] <;> constructor <;> linarith
    calc _ ≤ C * (|u.im| + 4) ^ 5 :=
          hΛ u (by rw [hu]; constructor <;> linarith [hre.1, hre.2]) h1.1
      _ ≤ _ := by gcongr; linarith [h1.2]
  have b1 := hb (1 / 2 + s + t * I) (by simp) (Or.inl (by simp))
  have b2 := hb (1 / 2 + s - t * I) (by simp) (Or.inr (by simp))
  have hx2 : s.re ^ 2 ≤ 1 := by nlinarith [hre.1, hre.2]
  have hs : 1 ≤ ‖s‖ := by linarith [abs_im_le_norm s]
  rw [F_norm]
  calc _ ≤ (C * (|s.im| + t + 4) ^ 5) ^ 2 * (C * (|s.im| + t + 4) ^ 5) ^ 2 *
        Real.exp (1 - s.im ^ 2) / 1 := by
        gcongr
    _ = _ := by ring

lemma B_thin : ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 1 ≤ t →
    ‖B (F t) (t - 1 / 2) (t + 1 / 2)‖ ≤ K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) ∧
    ‖B (F t) (-t - 1 / 2) (-t + 1 / 2)‖ ≤ K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) := by
  obtain ⟨K, hK, hF⟩ := F_edge
  refine ⟨6 * K, by positivity, fun t ht => ⟨?_, ?_⟩⟩
  · have := B_norm_le (f := F t) (a := t - 1 / 2) (b := t + 1 / 2)
      (M := K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2)) (by linarith) (fun s hre him hb => ?_)
    · refine this.trans (le_of_eq ?_); ring
    · refine hF t ht s hre (Or.inl (abs_le.2 ⟨by linarith [him.1], by linarith [him.2]⟩)) ?_
      rcases hb with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; left; rw [h]; norm_num
      · right; right; left; rw [h]; norm_num
  · have := B_norm_le (f := F t) (a := -t - 1 / 2) (b := -t + 1 / 2)
      (M := K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2)) (by linarith) (fun s hre him hb => ?_)
    · refine this.trans (le_of_eq ?_); ring
    · refine hF t ht s hre (Or.inr (abs_le.2 ⟨by linarith [him.1], by linarith [him.2]⟩)) ?_
      rcases hb with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · right; right; right; rw [h, show -t - 1 / 2 + t = -(1 / 2) by ring]; norm_num
      · right; right; right; rw [h, show -t + 1 / 2 + t = 1 / 2 by ring]; norm_num

lemma horiz_tendsto {t : ℝ} (ht : 1 ≤ t) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Tendsto (fun T : ℝ => ∫ x in (-1 : ℝ)..1, F t (x + (σ * T : ℝ) * I)) atTop (𝓝 0) := by
  obtain ⟨K, hK, hF⟩ := F_horiz
  set c : ℝ := t + 4
  have hlim : Tendsto (fun T : ℝ => 2 * K * Nat.factorial 20 * Real.exp (c + 2) * Real.exp (-T))
      atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul
      (2 * K * Nat.factorial 20 * Real.exp (c + 2))
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (t + 1)] with T hT
  have hT0 : 0 ≤ T := by linarith
  have habs : |σ * T| = T := by rcases hσ with rfl | rfl <;> simp [abs_of_nonneg hT0]
  have hsq : (σ * T) ^ 2 = T ^ 2 := by rcases hσ with rfl | rfl <;> ring
  have hpt : ∀ x ∈ uIoc (-1 : ℝ) 1, ‖F t (x + (σ * T : ℝ) * I)‖ ≤
      K * (T + c) ^ 20 * Real.exp (1 - T ^ 2) := by
    intro x hx
    rw [uIoc_of_le (by norm_num)] at hx
    have := hF t ht (x + (σ * T : ℝ) * I) (by simpa using ⟨hx.1.le, hx.2⟩) (by simp [habs, hT])
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add, habs, hsq] at this
    simpa [c, add_assoc] using this
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans ?_
  have h1 := Real.pow_div_factorial_le_exp (T + c) (by positivity) 20
  have hf : (0:ℝ) < Nat.factorial 20 := by positivity
  rw [div_le_iff₀ hf] at h1
  have h2 : Real.exp (T + c) * Real.exp (1 - T ^ 2) ≤ Real.exp (c + 2) * Real.exp (-T) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [sq_nonneg (T - 1)])
  norm_num
  calc K * (T + c) ^ 20 * Real.exp (1 - T ^ 2) * 2
      ≤ K * (Real.exp (T + c) * Nat.factorial 20) * Real.exp (1 - T ^ 2) * 2 := by gcongr
    _ = 2 * K * Nat.factorial 20 * (Real.exp (T + c) * Real.exp (1 - T ^ 2)) := by ring
    _ ≤ 2 * K * Nat.factorial 20 * (Real.exp (c + 2) * Real.exp (-T)) := by gcongr
    _ = _ := by ring

/-! ### The line `Re s = 1` -/

/-- The divisor function `d(n) = σ₀(n)` as complex coefficients. -/
noncomputable def dz (n : ℕ) : ℂ := ((ArithmeticFunction.sigma 0 n : ℕ) : ℂ)

lemma dz_eq : dz = LSeries.convolution (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ))
    (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) := by
  have e : (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) =
      ⇑((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) := by
    ext n; simp
  have hs : (ArithmeticFunction.zeta : ArithmeticFunction ℕ) * ArithmeticFunction.zeta =
      ArithmeticFunction.sigma 0 := by
    rw [← ArithmeticFunction.zeta_mul_pow_eq_sigma, ArithmeticFunction.pow_zero_eq_zeta]
  rw [e, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul, hs]
  ext n; simp [dz]

/-- `ζ(u)² = Σ d(n) n^{-u}` for `Re u > 1`. -/
lemma zeta_sq {u : ℂ} (hu : 1 < u.re) :
    LSeriesSummable dz u ∧ HasSum (LSeries.term dz u) (riemannZeta u ^ 2) := by
  have hs := ArithmeticFunction.LSeriesSummable_zeta_iff.2 hu
  have hconv := LSeries_convolution' hs hs
  rw [← dz_eq, ArithmeticFunction.LSeries_zeta_eq_riemannZeta hu, ← sq] at hconv
  have hsum : LSeriesSummable dz u := by rw [dz_eq]; exact hs.convolution hs
  exact ⟨hsum, hconv ▸ hsum.hasSum⟩

/-- `d(n) n^{-3/2}`. -/
noncomputable def nn (n : ℕ) : ℝ := ‖LSeries.term dz (3 / 2 : ℂ) n‖

lemma nn_summable : Summable nn :=
  summable_norm_iff.2 (zeta_sq (u := 3 / 2) (by norm_num)).1

lemma nn_nonneg (n : ℕ) : 0 ≤ nn n := norm_nonneg _

lemma norm_term_dz {u : ℂ} (hu : u.re = 3 / 2) (n : ℕ) : ‖LSeries.term dz u n‖ = nn n := by
  have h32 : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
  rw [nn, LSeries.norm_term_eq, LSeries.norm_term_eq, hu, h32]

lemma norm_zeta_sq_le {u : ℂ} (hu : u.re = 3 / 2) : ‖riemannZeta u ^ 2‖ ≤ ∑' n, nn n := by
  have h := zeta_sq (u := u) (by rw [hu]; norm_num)
  have hs : Summable fun n => ‖LSeries.term dz u n‖ := summable_norm_iff.2 h.1
  rw [← h.2.tsum_eq]
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  exact tsum_congr (norm_term_dz hu)

lemma re_u1 (t y : ℝ) : (1 / 2 + (1 + y * I) + t * I : ℂ).re = 3 / 2 := by simp; norm_num

lemma re_u2 (t y : ℝ) : (1 / 2 + (1 + y * I) - t * I : ℂ).re = 3 / 2 := by simp; norm_num

lemma Gammaℝ_contAt {u : ℂ} (hu : 0 < u.re) : ContinuousAt Gammaℝ u := by
  have h := (differentiable_Gammaℝ_inv.continuous.continuousAt (x := u)).inv₀
    (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hu))
  have e : (fun s : ℂ => (Gammaℝ s)⁻¹)⁻¹ = Gammaℝ := by funext s; simp
  rwa [e] at h

/-- The weight `e^{s²} gRatio t s / s` on `s = 1 + iy`. -/
noncomputable def w (t y : ℝ) : ℂ := cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) / (1 + y * I)

lemma one_add_ne_zero (y : ℝ) : (1 + y * I : ℂ) ≠ 0 := ne_of_re_ne (by simp)

lemma w_cont (t : ℝ) : Continuous (w t) := by
  have hG : ∀ c : ℂ, c.re = 1 / 2 → Continuous fun y : ℝ => Gammaℝ (c + (1 + y * I)) := by
    intro c hc
    rw [continuous_iff_continuousAt]; intro y
    exact ContinuousAt.comp (g := Gammaℝ) (f := fun y : ℝ => c + (1 + y * I)) (x := y)
      (Gammaℝ_contAt (by simp [hc]; norm_num)) (by fun_prop)
  have h1 := hG (1 / 2 + t * I) (by simp)
  have h2 := hG (1 / 2 - t * I) (by simp)
  have e1 : ∀ y : ℝ, (1 / 2 + (1 + y * I) + t * I : ℂ) = 1 / 2 + t * I + (1 + y * I) := fun y => by ring
  have e2 : ∀ y : ℝ, (1 / 2 + (1 + y * I) - t * I : ℂ) = 1 / 2 - t * I + (1 + y * I) := fun y => by ring
  unfold w gRatio
  simp_rw [e1, e2]
  exact ((by fun_prop : Continuous fun y : ℝ => cexp ((1 + y * I) ^ 2)).mul
    (((h1.mul h2).div_const _).pow 2)).div (by fun_prop) one_add_ne_zero

lemma w_bound (t : ℝ) : ∃ K : ℝ, ∀ y : ℝ, ‖w t y‖ ≤ K * Real.exp (-y ^ 2) := by
  set G := Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I)
  refine ⟨(Real.Gamma (3 / 4) ^ 2 / ‖G‖) ^ 2 * Real.exp 1, fun y => ?_⟩
  have hΓ : ∀ c : ℂ, c.re = 3 / 2 → ‖Gammaℝ c‖ ≤ Real.Gamma (3 / 4) := by
    intro c hc
    have := norm_Gammaℝ_le (u := c) (by rw [hc]; norm_num)
    rwa [hc, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at this
  have hg : ‖gRatio t (1 + y * I)‖ ≤ (Real.Gamma (3 / 4) ^ 2 / ‖G‖) ^ 2 := by
    unfold gRatio
    rw [norm_pow, norm_div, norm_mul]
    have a1 := hΓ _ (re_u1 t y)
    have a2 := hΓ _ (re_u2 t y)
    gcongr
    calc _ ≤ Real.Gamma (3 / 4) * Real.Gamma (3 / 4) := by gcongr
      _ = _ := by ring
  have he : ‖cexp ((1 + y * I) ^ 2)‖ = Real.exp 1 * Real.exp (-y ^ 2) := by
    rw [Complex.norm_exp, ← Real.exp_add]; congr 1; simp [sq]; ring
  have hs : 1 ≤ ‖(1 + y * I : ℂ)‖ := by
    have := abs_re_le_norm (1 + y * I : ℂ); simp at this ⊢; linarith
  unfold w
  rw [norm_div, norm_mul, he]
  calc _ ≤ Real.exp 1 * Real.exp (-y ^ 2) * (Real.Gamma (3 / 4) ^ 2 / ‖G‖) ^ 2 / 1 := by gcongr
    _ = _ := by ring

lemma w_int (t : ℝ) : Integrable (w t) := by
  obtain ⟨K, hK⟩ := w_bound t
  refine Integrable.mono' ((integrable_exp_neg_mul_sq one_pos).const_mul K)
    (w_cont t).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  simpa using hK y

lemma F_eq0 (t y : ℝ) : F t (1 + y * I) = D t * (riemannZeta (1 / 2 + (1 + y * I) + t * I) ^ 2 *
    riemannZeta (1 / 2 + (1 + y * I) - t * I) ^ 2) * w t y := by
  have h1 : 0 < (1 / 2 + (1 + y * I) + t * I : ℂ).re := by rw [re_u1]; norm_num
  have h2 : 0 < (1 / 2 + (1 + y * I) - t * I : ℂ).re := by rw [re_u2]; norm_num
  have hG : Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I) ≠ 0 :=
    mul_ne_zero (Gammaℝ_ne_zero_of_re_pos (by rw [re_half_add]; norm_num))
      (Gammaℝ_ne_zero_of_re_pos (by rw [re_half_sub]; norm_num))
  have hA := Gammaℝ_ne_zero_of_re_pos (s := 1 / 2 + t * I) (by rw [re_half_add]; norm_num)
  have hB := Gammaℝ_ne_zero_of_re_pos (s := 1 / 2 - t * I) (by rw [re_half_sub]; norm_num)
  simp only [F, Z, w, gRatio, D]
  rw [Lambda_eq h1, Lambda_eq h2]
  set A := Gammaℝ (1 / 2 + t * I)
  set B' := Gammaℝ (1 / 2 - t * I)
  set P := Gammaℝ (1 / 2 + (1 + y * I) + t * I)
  set Q := Gammaℝ (1 / 2 + (1 + y * I) - t * I)
  set z1 := riemannZeta (1 / 2 + (1 + y * I) + t * I)
  set z2 := riemannZeta (1 / 2 + (1 + y * I) - t * I)
  set s := (1 + y * I : ℂ)
  field_simp

/-- The `(a,b)` term of the AFE integrand on `Re s = 1`. -/
noncomputable def g (t : ℝ) (p : ℕ × ℕ) (y : ℝ) : ℂ :=
  LSeries.term dz (1 / 2 + (1 + y * I) + t * I) p.1 *
    LSeries.term dz (1 / 2 + (1 + y * I) - t * I) p.2 * w t y

lemma F_eq (t y : ℝ) : F t (1 + y * I) = D t * ∑' p, g t p y := by
  have h1 := zeta_sq (u := 1 / 2 + (1 + y * I) + t * I) (by rw [re_u1]; norm_num)
  have h2 := zeta_sq (u := 1 / 2 + (1 + y * I) - t * I) (by rw [re_u2]; norm_num)
  have hs1 : Summable fun n => ‖LSeries.term dz (1 / 2 + (1 + y * I) + t * I) n‖ :=
    summable_norm_iff.2 h1.1
  have hs2 : Summable fun n => ‖LSeries.term dz (1 / 2 + (1 + y * I) - t * I) n‖ :=
    summable_norm_iff.2 h2.1
  rw [F_eq0, ← h1.2.tsum_eq, ← h2.2.tsum_eq, tsum_mul_tsum_of_summable_norm hs1 hs2,
    mul_assoc, ← tsum_mul_right]
  simp only [g]

lemma norm_g (t : ℝ) (p : ℕ × ℕ) (y : ℝ) : ‖g t p y‖ = nn p.1 * nn p.2 * ‖w t y‖ := by
  simp only [g, norm_mul, norm_term_dz (re_u1 t y), norm_term_dz (re_u2 t y)]

lemma term_cont (n : ℕ) (c : ℂ) : Continuous fun y : ℝ => LSeries.term dz (c + y * I) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [LSeries.term_zero]; exact continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    refine continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn)))
      (fun y => ?_)
    rw [Ne, cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast hn)

lemma g_int (t : ℝ) (p : ℕ × ℕ) : Integrable (g t p) := by
  have c1 := term_cont p.1 (3 / 2 + t * I)
  have c2 := term_cont p.2 (3 / 2 - t * I)
  have e1 : ∀ y : ℝ, (1 / 2 + (1 + y * I) + t * I : ℂ) = 3 / 2 + t * I + y * I := fun y => by ring
  have e2 : ∀ y : ℝ, (1 / 2 + (1 + y * I) - t * I : ℂ) = 3 / 2 - t * I + y * I := fun y => by ring
  have hc : Continuous (g t p) := by
    unfold g; simp_rw [e1, e2]; exact (c1.mul c2).mul (w_cont t)
  refine Integrable.mono' ((w_int t).norm.const_mul (nn p.1 * nn p.2)) hc.aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  rw [norm_g]

lemma g_norm_integral (t : ℝ) (p : ℕ × ℕ) :
    ∫ y, ‖g t p y‖ = nn p.1 * nn p.2 * ∫ y, ‖w t y‖ := by
  simp_rw [norm_g]; exact integral_const_mul _ _

/-- `g t (a,b) y = d(a) d(b) (ab)^{-1/2} (b/a)^{it} · e^{s²} gRatio t s (ab)^{-s} / s`, `s = 1 + iy`. -/
lemma g_eq (t y : ℝ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    g t (a, b) y = dz a * dz b / (Real.sqrt ((a : ℝ) * b) : ℂ) * ((b : ℂ) / a) ^ ((t : ℂ) * I) *
      (cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) * (((a : ℝ) * b : ℝ) : ℂ) ^ (-(1 + y * I)) /
        (1 + y * I)) := by
  have ha' : (0:ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero ha
  have hb' : (0:ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb
  set La := Real.log a
  set Lb := Real.log b
  have hca : ∀ z : ℂ, (a : ℂ) ^ z = cexp (La * z) := fun z => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast ha), ← Complex.natCast_log]
  have hcb : ∀ z : ℂ, (b : ℂ) ^ z = cexp (Lb * z) := fun z => by
    rw [cpow_def_of_ne_zero (by exact_mod_cast hb), ← Complex.natCast_log]
  have hdiv : ((b : ℂ) / a) ^ ((t : ℂ) * I) = cexp (((Lb - La : ℝ) : ℂ) * ((t : ℂ) * I)) := by
    have e : ((b : ℂ) / a) = ((b / a : ℝ) : ℂ) := by push_cast; ring
    rw [e, cpow_def_of_ne_zero (by exact_mod_cast (div_pos hb' ha').ne'),
      ← Complex.ofReal_log (div_pos hb' ha').le, Real.log_div hb'.ne' ha'.ne']
  have hx : ((((a : ℝ) * b : ℝ)) : ℂ) ^ (-(1 + y * I)) =
      cexp (((La + Lb : ℝ) : ℂ) * (-(1 + y * I))) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (mul_pos ha' hb').ne'),
      ← Complex.ofReal_log (mul_pos ha' hb').le, Real.log_mul ha'.ne' hb'.ne']
  have hsq : (Real.sqrt ((a : ℝ) * b) : ℂ) = cexp (((La + Lb) / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (mul_pos ha' hb'), Real.log_mul ha'.ne' hb'.ne',
      Complex.ofReal_exp]
    congr 1; simp only [La, Lb]; push_cast; ring
  have key : (cexp (La * (1 / 2 + (1 + y * I) + t * I)))⁻¹ *
      (cexp (Lb * (1 / 2 + (1 + y * I) - t * I)))⁻¹ =
      (cexp (((La + Lb) / 2 : ℝ) : ℂ))⁻¹ * cexp (((Lb - La : ℝ) : ℂ) * ((t : ℂ) * I)) *
        cexp (((La + Lb : ℝ) : ℂ) * (-(1 + y * I))) := by
    rw [← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  dsimp only [g]
  rw [LSeries.term_of_ne_zero ha, LSeries.term_of_ne_zero hb, hca, hcb, hdiv, hx, hsq]
  unfold w
  calc _ = dz a * dz b * ((cexp (La * (1 / 2 + (1 + y * I) + t * I)))⁻¹ *
        (cexp (Lb * (1 / 2 + (1 + y * I) - t * I)))⁻¹) *
        (cexp ((1 + y * I) ^ 2) * gRatio t (1 + y * I) / (1 + y * I)) := by ring
    _ = _ := by rw [key]; ring

lemma g_integral (t : ℝ) (p : ℕ × ℕ) : (1 / (2 * Real.pi)) * ∫ y, g t p y = afeTerm t p := by
  obtain ⟨a, b⟩ := p
  by_cases h : a = 0 ∨ b = 0
  · have : ∀ y, g t (a, b) y = 0 := by
      intro y; rcases h with rfl | rfl <;> simp [g, LSeries.term_zero]
    simp only [this, integral_zero, mul_zero, afeTerm, if_pos h]
  · push Not at h
    have h' : ¬((a, b).1 = 0 ∨ (a, b).2 = 0) := by simpa using h
    rw [afeTerm, if_neg h']
    simp_rw [g_eq t _ h.1 h.2]
    rw [integral_const_mul, Vafe]
    simp only [dz]
    ring

lemma F_integrable (t : ℝ) : Integrable fun y : ℝ => F t (1 + y * I) := by
  have h0 : 0 ≤ ∑' n, nn n := tsum_nonneg nn_nonneg
  refine Integrable.mono' ((w_int t).norm.const_mul (‖D t‖ * ((∑' n, nn n) * (∑' n, nn n))))
    (F_cont_right t).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [F_eq0, norm_mul, norm_mul, norm_mul]
  have h1 := norm_zeta_sq_le (re_u1 t y)
  have h2 := norm_zeta_sq_le (re_u2 t y)
  calc _ ≤ ‖D t‖ * ((∑' n, nn n) * (∑' n, nn n)) * ‖w t y‖ := by gcongr
    _ = _ := rfl

lemma contour {t : ℝ} (ht : 1 ≤ t) :
    2 * I * ∫ y : ℝ, F t (1 + y * I) =
      2 * Real.pi * I * Z t 0 + B (F t) (t - 1 / 2) (t + 1 / 2) + B (F t) (-t - 1 / 2) (-t + 1 / 2) := by
  set K := 2 * Real.pi * I * Z t 0 + B (F t) (t - 1 / 2) (t + 1 / 2) +
    B (F t) (-t - 1 / 2) (-t + 1 / 2) with hK
  have hadd := B_add (F_cont_right t) (F_cont_left t)
  have hz : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Icc a b, y ≠ 0 ∧ y + t ≠ 0 ∧ y - t ≠ 0) → B (F t) a b = 0 := by
    intro a b hab h
    refine B_zero (fun s _ hs => ?_)
    rw [uIcc_of_le hab] at hs
    obtain ⟨h0, h1, h2⟩ := h s.im hs
    exact F_diff_im (ne_of_im_ne (by simp) h0) h1 h2
  have hT : ∀ T : ℝ, t + 1 ≤ T → B (F t) (-T) T = K := by
    intro T hT
    have z1 : B (F t) (-T) (-t - 1 / 2) = 0 := hz _ _ (by linarith) (fun y hy => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [hy.1, hy.2])
    have z2 : B (F t) (-t + 1 / 2) (-1 / 2) = 0 := hz _ _ (by linarith) (fun y hy => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [hy.1, hy.2])
    have z3 : B (F t) (1 / 2) (t - 1 / 2) = 0 := hz _ _ (by linarith) (fun y hy => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [hy.1, hy.2])
    have z4 : B (F t) (t + 1 / 2) T = 0 := hz _ _ (by linarith) (fun y hy => by
      refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith [hy.1, hy.2])
    rw [← hadd (-T) (-t - 1 / 2) T, ← hadd (-t - 1 / 2) (-t + 1 / 2) T,
      ← hadd (-t + 1 / 2) (-1 / 2) T, ← hadd (-1 / 2) (1 / 2) T, ← hadd (1 / 2) (t - 1 / 2) T,
      ← hadd (t - 1 / 2) (t + 1 / 2) T, z1, z2, z3, z4, B_pole ht, hK]
    ring
  have hvert : ∀ T : ℝ, ∫ y in (-T)..T, F t (-1 + y * I) = -∫ y in (-T)..T, F t (1 + y * I) := by
    intro T
    have e : ∀ y : ℝ, F t (-1 + y * I) = -F t (1 + ((-y : ℝ) : ℂ) * I) := by
      intro y
      rw [← F_neg]; congr 1; push_cast; ring
    simp_rw [e]
    rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg
      (fun y : ℝ => F t (1 + (y : ℂ) * I)), neg_neg]
  set J := ∫ y : ℝ, F t (1 + y * I)
  have h1 : Tendsto (fun T : ℝ => ∫ x in (-1 : ℝ)..1, F t (x + ((-T : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using horiz_tendsto ht (-1) (Or.inr rfl)
  have h2 : Tendsto (fun T : ℝ => ∫ x in (-1 : ℝ)..1, F t (x + (T : ℂ) * I)) atTop (𝓝 0) := by
    simpa only [one_mul] using horiz_tendsto ht 1 (Or.inl rfl)
  have h3 : Tendsto (fun T : ℝ => ∫ y in (-T)..T, F t (1 + y * I)) atTop (𝓝 J) :=
    intervalIntegral_tendsto_integral (F_integrable t) tendsto_neg_atTop_atBot tendsto_id
  have h4 := (h1.sub h2).add ((h3.const_mul I).sub ((h3.neg).const_mul I))
  rw [show (0:ℂ) - 0 + (I * J - I * -J) = 2 * I * J by ring] at h4
  have hlim : Tendsto (fun T : ℝ => B (F t) (-T) T) atTop (𝓝 (2 * I * J)) := by
    refine h4.congr (fun T => ?_)
    simp only [B, hvert T]
    ring
  have hev : (fun _ : ℝ => K) =ᶠ[atTop] (fun T => B (F t) (-T) T) :=
    (eventually_ge_atTop (t + 1)).mono (fun T h => (hT T h).symm)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev)

lemma series (t : ℝ) :
    Summable (afeTerm t) ∧ (1 / (2 * Real.pi)) * ∫ y : ℝ, F t (1 + y * I) = D t * ∑' p, afeTerm t p := by
  have hsumN : Summable fun p : ℕ × ℕ => ∫ y, ‖g t p y‖ := by
    simp_rw [g_norm_integral]
    exact (nn_summable.mul_of_nonneg nn_summable nn_nonneg nn_nonneg).mul_right _
  have hswap := integral_tsum_of_summable_integral_norm (g_int t) hsumN
  have hA : ∀ p, afeTerm t p = (1 / (2 * Real.pi)) * ∫ y, g t p y := fun p => (g_integral t p).symm
  have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
    rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hsum : Summable (afeTerm t) := by
    refine Summable.of_norm_bounded (hsumN.mul_left (1 / (2 * Real.pi))) (fun p => ?_)
    rw [hA, norm_mul, hc]
    gcongr
    exact norm_integral_le_integral_norm _
  refine ⟨hsum, ?_⟩
  simp_rw [F_eq]
  rw [integral_const_mul, ← hswap]
  simp_rw [hA]
  rw [tsum_mul_left]
  ring

lemma Z_zero (t : ℝ) : Z t 0 = D t * ((‖riemannZeta (1 / 2 + t * I)‖ ^ 4 : ℝ) : ℂ) := by
  have h1 : (0:ℝ) < (1 / 2 + t * I : ℂ).re := by rw [re_half_add]; norm_num
  have h2 : (0:ℝ) < (1 / 2 - t * I : ℂ).re := by rw [re_half_sub]; norm_num
  have hc : (1 / 2 - t * I : ℂ) = starRingEnd ℂ (1 / 2 + t * I) := by
    apply Complex.ext <;> simp
  have hz : riemannZeta (1 / 2 - t * I) = starRingEnd ℂ (riemannZeta (1 / 2 + t * I)) := by
    rw [hc, riemannZeta_conj]
  have hn : riemannZeta (1 / 2 + t * I) * starRingEnd ℂ (riemannZeta (1 / 2 + t * I)) =
      ((‖riemannZeta (1 / 2 + t * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [Z, D, add_zero]
  rw [Lambda_eq h1, Lambda_eq h2, hz]
  calc _ = (Gammaℝ (1 / 2 + ↑t * I) * Gammaℝ (1 / 2 - ↑t * I)) ^ 2 *
        (riemannZeta (1 / 2 + t * I) * starRingEnd ℂ (riemannZeta (1 / 2 + t * I))) ^ 2 := by ring
    _ = _ := by rw [hn]; push_cast; ring

lemma final_exp (A : ℝ) : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) * Real.exp (A * t) ≤ C * Real.exp (-t) := by
  refine ⟨(Nat.factorial 10 : ℝ) * Real.exp ((A + 3) ^ 2 / 4 + 11 / 4), fun t ht => ?_⟩
  have h1 := Real.pow_div_factorial_le_exp (t + 3) (by linarith) 10
  have hf : (0:ℝ) < Nat.factorial 10 := by positivity
  rw [div_le_iff₀ hf] at h1
  calc (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) * Real.exp (A * t)
      ≤ (Real.exp (t + 3) * Nat.factorial 10) * Real.exp (-(t - 1 / 2) ^ 2) * Real.exp (A * t) := by
        gcongr
    _ = Nat.factorial 10 * (Real.exp (t + 3) * Real.exp (-(t - 1 / 2) ^ 2) * Real.exp (A * t)) := by
        ring
    _ = Nat.factorial 10 * Real.exp (t + 3 + -(t - 1 / 2) ^ 2 + A * t) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Nat.factorial 10 * Real.exp ((A + 3) ^ 2 / 4 + 11 / 4 + -t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.le
        nlinarith [sq_nonneg (t - (A + 3) / 2)]
    _ = _ := by rw [Real.exp_add]; ring

end AFE17

namespace P2mLib.M17

open AFE17 in
theorem zeta_fourth_afe : ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
    Summable (afeTerm t) ∧
    ‖(((‖riemannZeta (1 / 2 + t * I)‖ ^ 4 : ℝ)) : ℂ) - 2 * ∑' p, afeTerm t p‖ ≤ C * Real.exp (-t) := by
  obtain ⟨K, hK, hB⟩ := B_thin
  obtain ⟨C₁, hC₁⟩ := final_exp (2 * Real.pi)
  refine ⟨2 * K * Real.Gamma (3 / 4) ^ 4 * C₁ / (2 * Real.pi), fun t ht => ?_⟩
  obtain ⟨hsum, hser⟩ := series t
  refine ⟨hsum, ?_⟩
  have hD := D_ne_zero t
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 := contour ht
  have h3 := Z_zero t
  set J := ∫ y : ℝ, F t (1 + y * I)
  set Bt := B (F t) (t - 1 / 2) (t + 1 / 2)
  set Bm := B (F t) (-t - 1 / 2) (-t + 1 / 2)
  set Sg := ∑' p, afeTerm t p
  set z4 : ℂ := ((‖riemannZeta (1 / 2 + t * I)‖ ^ 4 : ℝ) : ℂ)
  have hkey : z4 - 2 * Sg = -(Bt + Bm) * (D t)⁻¹ / (2 * Real.pi * I) := by
    have eζ : z4 = Z t 0 / D t := by rw [h3]; field_simp
    have eS : Sg = (1 / (2 * Real.pi)) * J / D t := by rw [hser]; field_simp
    rw [eζ, eS]
    field_simp
    linear_combination (-1 : ℂ) * h1
  rw [hkey]
  have hn : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by
    simp [abs_of_pos Real.pi_pos]
  rw [norm_div, norm_mul, norm_neg, hn]
  obtain ⟨hB1, hB2⟩ := hB t ht
  have hDi := norm_D_inv_le t
  rw [abs_of_pos (by linarith : (0:ℝ) < t)] at hDi
  have hE := hC₁ t ht
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [div_le_iff₀ hpos]
  have hG : 0 ≤ Real.Gamma (3 / 4) := (Real.Gamma_pos_of_pos (by norm_num)).le
  calc ‖Bt + Bm‖ * ‖(D t)⁻¹‖
      ≤ (2 * (K * (t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2))) *
          (Real.Gamma (3 / 4) ^ 4 * Real.exp (2 * Real.pi * t)) := by
        gcongr
        · exact (norm_add_le _ _).trans (by linarith)
    _ = 2 * K * Real.Gamma (3 / 4) ^ 4 *
          ((t + 3) ^ 10 * Real.exp (-(t - 1 / 2) ^ 2) * Real.exp (2 * Real.pi * t)) := by ring
    _ ≤ 2 * K * Real.Gamma (3 / 4) ^ 4 * (C₁ * Real.exp (-t)) := by gcongr
    _ = _ := by field_simp

end P2mLib.M17

end Solutions_Lib_M17_afe

open Complex

/-- The approximate functional equation for |ζ(1/2+it)|⁴, from the M17 afe Lib module. -/
theorem solution :
    let g : ℝ → ℂ → ℂ := fun t s =>
      (Gammaℝ (1 / 2 + s + t * I) * Gammaℝ (1 / 2 + s - t * I) /
        (Gammaℝ (1 / 2 + t * I) * Gammaℝ (1 / 2 - t * I))) ^ 2
    let V : ℝ → ℝ → ℂ := fun t x =>
      (1 / (2 * Real.pi)) * ∫ y : ℝ, cexp ((1 + y * I) ^ 2) * g t (1 + y * I) *
        (x : ℂ) ^ (-(1 + y * I)) / (1 + y * I)
    let a : ℝ → ℕ × ℕ → ℂ := fun t p =>
      if p.1 = 0 ∨ p.2 = 0 then 0 else
        ((ArithmeticFunction.sigma 0 p.1 : ℕ) : ℂ) * ((ArithmeticFunction.sigma 0 p.2 : ℕ) : ℂ) /
          (Real.sqrt ((p.1 : ℝ) * p.2) : ℂ) * ((p.2 : ℂ) / p.1) ^ ((t : ℂ) * I) *
          V t ((p.1 : ℝ) * p.2)
    ∃ C : ℝ, ∀ t : ℝ, 1 ≤ t →
      Summable (a t) ∧
      ‖(((‖riemannZeta (1 / 2 + t * I)‖ ^ 4 : ℝ)) : ℂ) - 2 * ∑' p, a t p‖ ≤ C * Real.exp (-t) :=
  P2mLib.M17.zeta_fourth_afe

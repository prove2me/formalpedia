-- Prove2me | solution 1 for DirichletTransform.TwoVariable.sum_antidiagonal_quadraticSeriesCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:51.464559+00:00
-- url     : https://prove2.me/submissions/67776f2a-99b0-4dbe-9954-a5fdc32b4c92

module
public import Definitions.hex_02.hex_a3.Def_Pochhammer_BinomialSeries
public import Definitions.hex_f3.hex_77.Def_Pochhammer_Identities
public import Definitions.hex_8b.hex_fe.Def_Pochhammer_Vandermonde
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Data.Nat.Choose.Bounds
public import Definitions.hex_92.hex_48.Def_Carlson_TwoVariable_QuadraticSeries
public import Theorems.hex_00.hex_8c.Thm_ascPochhammer_add_eval
public import Theorems.hex_92.hex_a7.Thm_ascPochhammer_eval_add
public import Theorems.hex_ec.hex_42.Thm_ascPochhammer_eval_reflect

section
open Complex
open scoped Classical
@[expose] public section
noncomputable section
namespace DirichletTransform.TwoVariable
private lemma pochhammer_ne_zero {c : ℂ} (hc : 0 < c.re) (n : ℕ) :
    (ascPochhammer ℂ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hk⟩
  have h := congrArg Complex.re hk
  simp only [natCast_re, neg_re] at h
  linarith
end DirichletTransform.TwoVariable
end
end
end

set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable
namespace DirichletTransform.TwoVariable
theorem _root_.solution (a c : ℂ) (hc : 0 < c.re) (n : ℕ) :
    ∑ mk ∈ Finset.antidiagonal n, quadraticSeriesCoeff a c mk.1 mk.2 =
      (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a + 1 - c) /
        ((ascPochhammer ℂ n).eval c * n.factorial) := by
  have hterm (m k : ℕ) (hmk : m + k = n) :
      quadraticSeriesCoeff a c m k =
        (ascPochhammer ℂ n).eval a / ((ascPochhammer ℂ n).eval c * n.factorial) *
          ((n.choose m : ℂ) * ((ascPochhammer ℂ m).eval (a + n) *
            (ascPochhammer ℂ k).eval (1 - c - n))) := by
    have ha : (ascPochhammer ℂ (2 * m + k)).eval a =
        (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ m).eval (a + n) := by
      rw [show 2 * m + k = n + m by omega, ascPochhammer_add_eval]
    have hcm := ascPochhammer_add_eval c m k
    rw [hmk] at hcm
    have hreflect : (ascPochhammer ℂ k).eval (1 - c - n) =
        (-1 : ℂ) ^ k * (ascPochhammer ℂ k).eval (c + m) := by
      rw [show (1 : ℂ) - c - n = 1 - (c + m) - k by rw [← hmk]; push_cast; ring,
        ascPochhammer_eval_reflect]
    have hfac : (n.choose m : ℂ) * (m.factorial : ℂ) * k.factorial = n.factorial := by
      exact_mod_cast (by simpa [← hmk] using
        (Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)))
    dsimp [quadraticSeriesCoeff]
    rw [ha, hreflect]
    have hfactorial (l : ℕ) : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have hchoose : (n.choose m : ℂ) = n.factorial / ((m.factorial : ℂ) * k.factorial) := by
      apply (eq_div_iff (mul_ne_zero (hfactorial m) (hfactorial k))).mpr
      simpa only [mul_assoc] using hfac
    rw [hchoose]
    field_simp [pochhammer_ne_zero hc m, pochhammer_ne_zero hc n, hfactorial]
    rw [hcm]
    ring
  simp_rw [Finset.sum_congr rfl (fun mk hmk => hterm mk.1 mk.2 (Finset.mem_antidiagonal.mp hmk))]
  rw [← Finset.mul_sum, ← ascPochhammer_eval_add]
  rw [show a + (n : ℂ) + (1 - c - n) = a + 1 - c by ring]
  ring
end DirichletTransform.TwoVariable

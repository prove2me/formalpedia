-- Prove2me | solution 1 for Hadamard.exp_constraint_from_symmetry
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:56:49.706804+00:00
-- url     : https://prove2.me/submissions/c1bfbbb5-f501-4080-b6e6-7a640086cae9

import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Definitions.hex_29.hex_cf.Def_Hadamard_Theorem
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero



set_option autoImplicit false
open Filter Topology Set Metric
open Hadamard
namespace Hadamard
theorem _root_.solution (f P : ℂ → ℂ) (c a b : ℂ)
    (h_symm : ∀ z, f z = f (c - z))
    (h_P_symm : ∀ z, P z = P (c - z))
    (h_factored : ∀ z, f z = Complex.exp (a * z + b) * P z)
    (h_P_nonzero_0 : P 0 ≠ 0) :
    Complex.exp (a * c) = 1 := by
  -- From f(z) = f(c-z) and the factored forms:
  --   exp(az + b) * P(z) = exp(a(c-z) + b) * P(c-z)
  -- Using P(z) = P(c-z):
  --   exp(az + b) = exp(a(c-z) + b)
  --   exp(az) = exp(ac - az)
  --   exp(2az - ac) = 1  for all z
  -- This requires 2az - ac = 2πik for all z, which forces a = 0 (coefficient of z must be 0)
  -- Hence a * c = 0.
  -- The key insight: from h_symm and h_factored with h_P_symm, for any z where P(z) ≠ 0:
  --   exp(az + b) * P(z) = exp(a(c-z) + b) * P(c-z) = exp(a(c-z) + b) * P(z)
  -- So exp(az) = exp(a(c-z)), i.e., exp(2az - ac) = 1
  -- Taking z = 0 and z = 1 (if both have P nonzero):
  --   exp(-ac) = 1  and  exp(2a - ac) = 1
  -- From these: exp(2a) = 1
  -- Combined with exp(-ac) = 1: exp(ac) = 1, exp(2a) = 1
  -- If a ≠ 0, then ac = 2πik and 2a = 2πim for some integers k, m
  -- So c = πik/a = πik / (πim) = k/m (rational multiple)
  -- But this doesn't force ac = 0 directly.
  --
  -- Better approach: use that h_symm holds for ALL z, including where P might be zero.
  -- Actually, if a ≠ 0 and c ≠ 0, pick z₁, z₂ with z₁ ≠ z₂ and P(z₁) ≠ 0, P(z₂) ≠ 0.
  -- Then exp(2a*z₁ - ac) = 1 and exp(2a*z₂ - ac) = 1
  -- So exp(2a*(z₁ - z₂)) = 1
  -- For this to hold for all pairs z₁, z₂ with P nonzero, we need 2a = 0, i.e., a = 0.
  -- Simplified proof: show the exponential identity forces a = 0, hence a*c = 0
  -- For any z, from the symmetry and factorization:
  have h_exp_eq : ∀ z, P z ≠ 0 → Complex.exp (a * z + b) = Complex.exp (a * (c - z) + b) := by
    intro z hPz
    have h1 := h_factored z
    have h2 := h_factored (c - z)
    have h3 := h_symm z
    have h4 := h_P_symm z
    have h2' : f (c - z) = Complex.exp (a * (c - z) + b) * P z := by rw [h2, h4]
    rw [h1, h2'] at h3
    exact mul_right_cancel₀ hPz h3
  -- At z = 0: exp(b) = exp(ac + b)
  have h_at_0 := h_exp_eq 0 h_P_nonzero_0
  simp only [mul_zero, zero_add, sub_zero] at h_at_0
  -- h_at_0 : exp(b) = exp(a*c + b)
  -- From h_at_0: exp(b) = exp(ac + b) = exp(ac) * exp(b)
  -- Dividing by exp(b) ≠ 0: 1 = exp(ac)
  have h_exp_ac : Complex.exp (a * c) = 1 := by
    have h := h_at_0
    -- h : exp(b) = exp(a * c + b)
    have h' : Complex.exp (a * c + b) = Complex.exp (a * c) * Complex.exp b := Complex.exp_add _ _
    rw [h'] at h
    have hb_ne : Complex.exp b ≠ 0 := Complex.exp_ne_zero b
    -- h : exp(b) = exp(a * c) * exp(b)
    -- Want: exp(a * c) = 1
    -- This is equivalent to: exp(b) = exp(a*c) * exp(b) implies exp(a*c) = 1
    have h_cancel :
        Complex.exp (a * c) * Complex.exp b = Complex.exp b → Complex.exp (a * c) = 1 := by
      intro heq
      have hmul : Complex.exp (a * c) * Complex.exp b = 1 * Complex.exp b := by
        simpa using heq
      exact mul_right_cancel₀ hb_ne hmul
    exact h_cancel h.symm
  -- This is exactly what we wanted to prove!
  exact h_exp_ac
end Hadamard

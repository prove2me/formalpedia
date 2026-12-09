-- Prove2me | Theorems.hex_0f.hex_1c.Thm_HKOT23_FiniteDecoder_exact_rounded_batch_operator
-- name    : HKOT23.FiniteDecoder.exact_rounded_batch_operator
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T00:55:44.100815+00:00
-- url     : https://prove2.me/theorems/0f1cc486-375b-5fac-8130-720fb103bfa2
-- title:
--   Exact Hermitian HKOT operator from rational columns
-- statement:
--   Compute each rank-one outcome projector from a common Gaussian-rational column denominator using signed scaled division. For a power-of-two batch size, the integer-centered sum represents the Hermitian rounded sample estimator with no further rounding. The resulting operator has exactly its matrix deviation norm.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_9d.hex_96.Thm_HKOT23_dyadic_estimator_exact_power_of_two
import Theorems.hex_ba.hex_19.Thm_HKOT23_hermitian_dyadic_rounding
import Mathlib
set_option autoImplicit false
open Matrix InnerProductSpace ContinuousLinearMap HKOT23
open scoped Matrix.Norms.L2Operator

open Classical in
theorem HKOT23.FiniteDecoder.exact_rounded_batch_operator {d : ℕ} (hd : 0 < d) (f h denominator : ℕ) (hden : 0 < denominator)
    (re im : Fin (2^h) → Fin d → ℤ)
    (U : Fin (2^h) → Matrix.unitaryGroup (Fin d) ℂ) (j : Fin (2^h) → Fin d)
    (hcol : ∀ t i, (U t).val i (j t) = ((re t i : ℂ) + (im t i : ℂ)*Complex.I)/(denominator:ℂ)) :
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let divRound (a : ℤ) := if a < 0 then -((2:ℤ)^f*(-a)/((denominator^2:ℕ):ℤ))
      else (2:ℤ)^f*a/((denominator^2:ℕ):ℤ)
    let R (V : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      fun x y => ((2:ℂ)^f)⁻¹ * ((chop (columnProjector V.val k x y).re:ℂ) +
        (chop (columnProjector V.val k x y).im:ℂ)*Complex.I)
    let G (t : Fin (2^h)) : Section5IntegerMatrix d :=
      ⟨fun x y => divRound (re t x*re t y+im t x*im t y),
       fun x y => divRound (im t x*re t y-re t x*im t y)⟩
    let B : Section5IntegerMatrix d :=
      ⟨fun x y => ((d:ℤ)+1)*(∑ t, (G t).re x y) - if x=y then (2:ℤ)^(f+h) else 0,
       fun x y => ((d:ℤ)+1)*(∑ t, (G t).im x y)⟩
    let estimate := (((d:ℝ)+1)/(2:ℝ)^h) • (∑ t, R (U t) (j t))-1
    (∀ V k, ‖R V k-columnProjector V.val k‖ ≤ 2*(d:ℝ)/(2:ℝ)^f) ∧
    IsSelfAdjoint (B.dyadicOperator (f+h)) ∧
    ∀ u : EuclideanSpace ℂ (Fin d),
      ‖B.dyadicOperator (f+h) - rankOne ℂ u u‖ = ‖vecMulVec u.ofLp (star u.ofLp) - estimate‖ := by sorry

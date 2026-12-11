-- Prove2me | Theorems.hex_07.hex_22.Thm_family050_exact_gluing_and_twisted_bidegrees
-- name    : family050_exact_gluing_and_twisted_bidegrees
-- status  : Proved
-- author  : @queelius
-- created : 2026-12-11T13:18:48.277541+00:00
-- url     : https://prove2.me/theorems/0722a782-0114-5050-828c-072c031da94a
-- title:
--   The exact Family 050 gluing exponent and twisted bidegrees
-- statement:
--   Use the printed rank-two matrices from the September 24 quadric-surface manuscript. In a characteristic-zero field take i² = −1, u² = 2 and v² = 3. The matrices A, B and A⁻¹B have determinant one and orders 6, 6 and 8. Their common exponents are precisely multiples of 24. The displayed complex radical agrees with the paper's exponential. For every even n = 2p the alternating bidegree recursion yields the printed n + 1 factors after the twist (n−1,n−1). Their component sum is (21mp(n+1) + (n+1)(n−1)) in each coordinate. For m ≥ 1 and n ≥ 2, both coordinates in every factor are nonnegative exactly when n−1 ≥ 3m. The result concerns the printed arithmetic, with the bundle geometry handled separately in the source. Original ledger by Alexander Richard Towell with Anthropic Claude assistance, and Lean proof with OpenAI Codex assistance.
-- source:
--   https://github.com/queelius/openai-math-counterexamples/tree/705d16973daae5c1f32a62059e9b4b23e38ecba8/rows/050/algebra/lean

import Mathlib
open Matrix

theorem family050_exact_gluing_and_twisted_bidegrees {F : Type} [Field F] [CharZero F]
    (i u v : F) (hi : i ^ 2 = -1) (hu : u ^ 2 = 2) (hv : v ^ 2 = 3) :
    let a := (1 + i * v) / 2
    let s := 1 / 2 - i * (1 + 2 * u) / (2 * v)
    let A : Matrix (Fin 2) (Fin 2) F := !![a, 0; 0, a⁻¹]
    let B : Matrix (Fin 2) (Fin 2) F := !![s, 1; u / 3, 1 - s]
    let C := A⁻¹ * B
    ((1 + Complex.I * (Real.sqrt 3 : ℂ)) / 2 =
      Complex.exp (Complex.I * (Real.pi / 3 : ℝ))) ∧
    A.det = 1 ∧ B.det = 1 ∧ C.det = 1 ∧
    A.trace = 1 ∧ B.trace = 1 ∧ C.trace = -u ∧ (A * B).trace = 1 + u ∧
    orderOf A = 6 ∧ orderOf B = 6 ∧ orderOf C = 8 ∧
    (∀ b : ℕ, (A ^ b = 1 ∧ B ^ b = 1 ∧ C ^ b = 1) ↔ 24 ∣ b) ∧
    (∀ (m : ℤ) (p : ℕ),
      let n : ℤ := 2 * (p : ℤ)
      let L₁ : ℤ × ℤ := (24 * m, 0)
      let L₂ : ℤ × ℤ := (0, 24 * m)
      let D : ℤ × ℤ := (3 * m, 3 * m)
      let K₁ := L₁ - D
      let K₂ := L₂ - D
      let iterate : ℕ → (ℤ × ℤ) → List (ℤ × ℤ) :=
        Nat.rec (fun twist => [twist]) (fun r rest twist =>
          (twist + (2 * (r + 1) : ℕ) • L₂) ::
          (twist + K₁ + (2 * (r + 1) - 1 : ℕ) • L₁) ::
          rest (twist + (K₁ + K₂)))
      let factors := iterate p (n - 1, n - 1)
      let raw := ((List.range' 0 p).flatMap fun (j : ℕ) => [
        (18 * m * j + n - 1, 18 * m * j + 24 * m * (n - 2 * j) + n - 1),
        (18 * m * j + 24 * m * (n - 2 * j) - 3 * m + n - 1,
         18 * m * j - 3 * m + n - 1)]) ++
        [(9 * m * n + n - 1, 9 * m * n + n - 1)]
      let total : ℤ := 21 * m * p * (2 * p + 1) + (2 * p + 1) * (2 * p - 1)
      factors = raw ∧ factors.length = 2 * p + 1 ∧ factors.sum = (total, total) ∧
      (1 ≤ m → 0 < p →
        ((∀ d ∈ factors, 0 ≤ d.1 ∧ 0 ≤ d.2) ↔ 3 * m ≤ n - 1))) := by sorry

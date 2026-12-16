-- Prove2me | solution 1 for QACTC0.theorem_21
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T08:25:23.885429+00:00
-- url     : https://prove2.me/submissions/c76f1a39-7119-4dbb-84d9-fffb190805a8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_39.hex_fc.Def_QACTC0_QACProb
import Definitions.hex_48.hex_f5.Def_QACTC0_BoolCircuit
import Theorems.hex_4b.hex_cd.Thm_QACTC0_corollary_23

set_option autoImplicit false
open GeoQAC GeoQAC.Supplement QACTC0 Matrix
open DHRUniq (IsUnitVec)

/-- On an all-equal block family the lift of Eq. (5) is just `f x`, provided `m ≥ 1`. -/
lemma lift_copies {n m : ℕ} (hm : 1 ≤ m) (f : (Fin n → Bool) → Bool)
    (x : Fin n → Bool) : lift f (fun _ : Fin m => x) = f x := by
  unfold lift
  by_cases hfx : f x = true
  · have hne : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    simp [hfx]
  · simp [hfx]

/-- **Theorem 21** from the Open milestone `corollary_23` (the lift computation). -/
theorem solution (f : (n : ℕ) → (Fin n → Bool) → Bool) (hf : InSymCircuits f) (c : ℕ) :
    ∃ (D K : ℕ) (m : ℕ → ℕ), ∀ n : ℕ, 1 ≤ m n ∧ m n ≤ K * (n + 1) ^ K ∧
      ∃ (q : ℕ) (C : QACCircuit (Fin q) D) (inp : Fin (m n) × Fin n ↪ Fin q) (out : Fin q),
        q ≤ K * (n + 1) ^ K ∧ ∀ x : Fin n → Bool,
          1 - ((2 : ℝ) ^ (n ^ c))⁻¹ ≤ outputProb C inp out (copies (m n) x) (f n x) := by
  rcases corollary_23 f hf c with ⟨m, D, K, h⟩
  refine ⟨D, K, m, ?_⟩
  intro n
  rcases h n with ⟨hm1, hmpoly, q, C, inp, out, hq, hgood⟩
  refine ⟨hm1, hmpoly, q, C, inp, out, hq, ?_⟩
  intro x
  have hx := hgood (fun _ : Fin (m n) => x)
  have hblocks : blocks (fun _ : Fin (m n) => x) = copies (m n) x := by rfl
  rw [hblocks, lift_copies hm1 (f n) x] at hx
  exact hx

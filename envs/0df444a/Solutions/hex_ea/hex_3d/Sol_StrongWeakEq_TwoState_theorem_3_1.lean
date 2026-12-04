-- Prove2me | solution 1 for StrongWeakEq.TwoState.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:55:30.257005+00:00
-- url     : https://prove2.me/submissions/00ca1c38-b277-4087-aea3-e0a5756c23ce

import Mathlib
import Definitions.hex_d2.hex_09.Def_StrongWeakEq_Existence_Model
import Definitions.hex_ac.hex_2f.Def_StrongWeakEq_Existence_SecondOrder
import Theorems.hex_b5.hex_8f.Thm_StrongWeakEq_Existence_theorem_3_1
namespace StrongWeakEq.TwoState

/-- Theorem 3.1, p. 7: under the standing assumptions (2.1)–(2.3) and (3.3)–(3.5), `Q* ∈ 𝒬` is a
weak equilibrium if and only if `Γ^{Q*}(Q*ᵢ) ≥ Γ^{Q*}(Qᵢ)` for all `(i, Q) ∈ S × 𝒬` (3.10). -/
theorem _root_.solution {N : ℕ} (D : Fin N → Set (Fin N → ℝ))
    (f : ℝ → Fin N → (Fin N → ℝ) → ℝ) (hS : StrongWeakEq.Existence.Standing D f) (hSB : StrongWeakEq.Existence.ShiftBound D f)
    (Qs : Matrix (Fin N) (Fin N) ℝ) (hQs : Qs ∈ StrongWeakEq.Existence.Controls D) :
    StrongWeakEq.Existence.IsWeakEquilibrium D f Qs ↔
      ∀ i, ∀ Q ∈ StrongWeakEq.Existence.Controls D, StrongWeakEq.Existence.Gamma f Qs i (Q i) ≤ StrongWeakEq.Existence.Gamma f Qs i (Qs i) := by
  first
  | exact ⟨(fun hh1 => (fun i => ((((StrongWeakEq.Existence.theorem_3_1 D f hS hSB Qs hQs)).mp hh1) i))), (fun hh2 => hh1)⟩
  | (intros; exact ⟨(fun hh1 => (fun i => ((((StrongWeakEq.Existence.theorem_3_1 D f hS hSB Qs hQs)).mp hh1) i))), (fun hh2 => hh1)⟩)
  | (apply StrongWeakEq.Existence.theorem_3_1 <;> first | assumption | infer_instance)

end StrongWeakEq.TwoState

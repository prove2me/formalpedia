-- Prove2me | solution 1 for GlobalTheory.FlagAnti.le_sum_of_injective
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:31:11.812726+00:00
-- url     : https://prove2.me/submissions/0bd98320-5fb0-4098-b988-d98c1aed93ca

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
namespace GlobalTheory.FlagAnti
private theorem portHelper3f07990a2fa0 (n : ℕ) : ∀ S : Finset ℕ, S.card = n → ∑ i ∈ Finset.range n, i ≤ ∑ s ∈ S, s := by
  induction n with
  | zero => intro S _; simp
  | succ n ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.1 (by omega)
    have hmem := S.max'_mem hne
    have hM : n ≤ S.max' hne := by
      have hsub : S ⊆ Finset.range (S.max' hne + 1) := fun x hx =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (S.le_max' x hx))
      have := Finset.card_le_card hsub
      simp only [Finset.card_range] at this
      omega
    have hc : (S.erase (S.max' hne)).card = n := by
      rw [Finset.card_erase_of_mem hmem]; omega
    have := ih _ hc
    rw [Finset.sum_range_succ, ← Finset.add_sum_erase S _ hmem]
    omega
end GlobalTheory.FlagAnti
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti

theorem solution {n : ℕ} {f : Fin n → ℕ} (hf : Function.Injective f) : n * (n - 1) / 2 ≤ ∑ i, f i := by
  have h := GlobalTheory.FlagAnti.portHelper3f07990a2fa0 n (Finset.univ.image f)
    (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin])
  rw [Finset.sum_image (fun x _ y _ h => hf h), Finset.sum_range_id] at h
  exact h

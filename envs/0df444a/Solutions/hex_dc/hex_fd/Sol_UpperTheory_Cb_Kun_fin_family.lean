-- Prove2me | solution 1 for UpperTheory.Cb.Kun.fin_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:33:20.876581+00:00
-- url     : https://prove2.me/submissions/4623c3a3-d09f-46be-9375-f74706f4bf28

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
  {E E' E'' : Type} [AddCommGroup E] [Module k E] [AddCommGroup E'] [Module k E'] [AddCommGroup E''] [Module k E'']
namespace UpperTheory.Cb.Kun
theorem _root_.solution {M : Type} [AddCommGroup M] [Module k M] (S : Set M) (hS : ∀ (c : k), ∀ x ∈ S, c • x ∈ S) {x : M}
    (hx : x ∈ Submodule.span k S) : ∃ (m : ℕ) (f : Fin m → M), (∀ l, f l ∈ S) ∧ x = ∑ l, f l := by
  refine Submodule.span_induction (p := fun x _ => ∃ (m : ℕ) (f : Fin m → M), (∀ l, f l ∈ S) ∧ x = ∑ l, f l)
    ?_ ?_ ?_ ?_ hx
  · intro x hx
    exact ⟨1, fun _ => x, fun _ => hx, by simp⟩
  · exact ⟨0, Fin.elim0, fun l => l.elim0, by simp⟩
  · rintro x y _ _ ⟨m, f, hf, rfl⟩ ⟨m', g, hg, rfl⟩
    refine ⟨m + m', Fin.append f g, fun l => ?_, ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
      · simpa using hf i
      · simpa using hg i
    · simp [Fin.sum_univ_add]
  · rintro c x _ ⟨m, f, hf, rfl⟩
    exact ⟨m, fun l => c • f l, fun l => hS c _ (hf l), by rw [Finset.smul_sum]⟩
end UpperTheory.Cb.Kun

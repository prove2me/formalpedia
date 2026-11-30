-- Prove2me | solution 1 for GlobalTheory.exists_maximal_rootsOfUnity_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:25:01.989031+00:00
-- url     : https://prove2.me/submissions/d315fe2e-7fc3-4512-a09a-eab377eba7e2

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
import Theorems.hex_65.hex_58.Thm_GlobalTheory_infinite_rootsOfUnity_of_isAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (F : Type) [Field F] [CharZero F] (d : ℕ)
    (a : MvPolynomial (Fin d) F) (ha : a ≠ 0) :
    ∃ P : Ideal (MvPolynomial (Fin d) F), P.IsMaximal ∧ a ∉ P ∧
      ∀ j, ∃ n : ℕ, 0 < n ∧ (MvPolynomial.X j : MvPolynomial (Fin d) F) ^ n - 1 ∈ P := by
  let K := AlgebraicClosure F
  have hex : ∃ ζ : Fin d → K, (∀ j, ∃ n : ℕ, 0 < n ∧ ζ j ^ n = 1) ∧
      MvPolynomial.aeval ζ a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply ha
    apply MvPolynomial.map_injective (algebraMap F K) (algebraMap F K).injective
    refine MvPolynomial.funext_set (fun _ => {z : K | ∃ n : ℕ, 0 < n ∧ z ^ n = 1})
      (fun _ => infinite_rootsOfUnity_of_isAlgClosed K) ?_
    intro x hx
    have := hcon x (fun j => hx j (Set.mem_univ j))
    rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, this]
    simp
  obtain ⟨ζ, hζ, hne⟩ := hex
  have hint : (MvPolynomial.aeval (R := F) ζ).toRingHom.IsIntegral := by
    refine RingHom.IsIntegral.tower_top (algebraMap F (MvPolynomial (Fin d) F)) _ ?_
    have : (MvPolynomial.aeval (R := F) ζ).toRingHom.comp (algebraMap F (MvPolynomial (Fin d) F))
        = algebraMap F K := by
      ext x
      simp
    rw [this]
    intro x
    exact Algebra.IsIntegral.isIntegral (R := F) x
  refine ⟨Ideal.comap (MvPolynomial.aeval (R := F) ζ).toRingHom ⊥, ?_, ?_, ?_⟩
  · haveI : (⊥ : Ideal K).IsMaximal := Ideal.bot_isMaximal
    exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ hint ⊥
  · simpa [Ideal.mem_comap] using hne
  · intro j
    obtain ⟨n, hn, h⟩ := hζ j
    exact ⟨n, hn, by simp [Ideal.mem_comap, h]⟩
end GlobalTheory

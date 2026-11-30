-- Prove2me | solution 1 for GlobalTheory.exists_noether_coordinates_sInf_rootsOfUnity_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:23:47.37854+00:00
-- url     : https://prove2.me/submissions/cb24f315-3421-4caa-a8ea-c1bdc756fcf0

import Mathlib
import Definitions.hex_c2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherCoordinatesSInfRootsOfUnityEqBot
import Theorems.hex_ee.hex_91.Thm_GlobalTheory_exists_maximal_rootsOfUnity_notMem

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
theorem _root_.solution :
    ∀ (F R : Type) [Field F] [CharZero F] [CommRing R] [IsDomain R] [Algebra F R]
      [Algebra.FiniteType F R],
    ∃ (d : ℕ) (t : Fin d → R),
      (∀ r : R, ∃ p : Polynomial (MvPolynomial (Fin d) F), p.Monic ∧
        p.eval₂ (MvPolynomial.aeval t).toRingHom r = 0) ∧
      sInf {m : Ideal R | m.IsMaximal ∧ ∀ j, ∃ n : ℕ, 0 < n ∧ t j ^ n - 1 ∈ m} = ⊥ := by
  intro F R _ _ _ _ _ _
  obtain ⟨d, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg F R
  have hg : MvPolynomial.aeval (fun j => g (MvPolynomial.X j)) = g := by
    ext j
    simp
  refine ⟨d, fun j => g (MvPolynomial.X j), ?_, ?_⟩
  · intro r
    rw [hg]
    exact hint r
  · letI : Algebra (MvPolynomial (Fin d) F) R := g.toRingHom.toAlgebra
    haveI : Algebra.IsIntegral (MvPolynomial (Fin d) F) R := ⟨fun r => hint r⟩
    apply Ideal.eq_bot_of_comap_eq_bot (R := MvPolynomial (Fin d) F)
    rw [eq_bot_iff]
    intro a haI
    rw [Ideal.mem_bot]
    by_contra ha
    obtain ⟨P, hP, haP, hX⟩ := exists_maximal_rootsOfUnity_notMem F d a ha
    have hker : RingHom.ker (algebraMap (MvPolynomial (Fin d) F) R) ≤ P := by
      intro x hx
      have : x = 0 := hinj (by rw [map_zero]; exact hx)
      rw [this]
      exact P.zero_mem
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := R) P hker
    apply haP
    rw [← hQP]
    rw [Ideal.mem_comap] at haI ⊢
    refine Submodule.mem_sInf.1 haI Q ⟨hQ, fun j => ?_⟩
    obtain ⟨n, hn, h⟩ := hX j
    refine ⟨n, hn, ?_⟩
    rw [← hQP, Ideal.mem_comap, map_sub, map_pow, map_one] at h
    exact h
end GlobalTheory

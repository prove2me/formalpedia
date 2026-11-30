-- Prove2me | solution 1 for P2M_ChowFormHeightComparison__CF_A_exists_eq_pr_391280ff9560
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:02:28.354721+00:00
-- url     : https://prove2.me/submissions/35ed81c1-cc4c-41bf-ba03-156258e10112

import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_80.hex_5d.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesIff
import Theorems.hex_4f.hex_6b.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_3917f1320904
import Theorems.hex_3a.hex_71.Thm_P2M_ChowFormHeightComparison__CF_A_mem_pr_homog_b150ce438c0c
import Theorems.hex_df.hex_25.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog_22246d59d779
import Theorems.hex_4d.hex_b8.Thm_P2M_ChowFormHeightComparison__CF_A_exists_homog__564954837950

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
open MvPolynomial
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal localMult linForm)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.A
variable {R A : Type} [CommRing R] [CommRing A] {m : ℕ} (c : R →+* A) (t : Fin m → A)
variable {c t}
variable {k : Fin m}
namespace ChowFormHeightComparison₂.CF.A
theorem _root_.solution (hs : Function.Surjective (eval₂Hom c t)) (hk : t k = 1) {W : Ideal (MvPolynomial (Fin m) R)}
    (hp : W.IsPrime) (hh : IsHomogIdeal W) (hX : X k ∉ W) (hle : pr c t ⊥ ≤ W) :
    ∃ q : Ideal A, q.IsPrime ∧ pr c t q = W := by
  have key {d : ℕ} {G : MvPolynomial (Fin m) R} (hG : G.IsHomogeneous d) :
      eval₂Hom c t G ∈ W.map (eval₂Hom c t) ↔ G ∈ W := by
    refine ⟨fun h => ?_, Ideal.mem_map_of_mem _⟩
    obtain ⟨w, hw, e⟩ := (Ideal.mem_map_iff_of_surjective _ hs).1 h
    obtain ⟨w', h1, h2, h3⟩ := exists_homog (c := c) hk w (N := d + w.totalDegree) (Nat.le_add_left _ _)
    have h4 : (G * X k ^ w.totalDegree).IsHomogeneous (d + w.totalDegree) := by
      simpa using hG.mul ((isHomogeneous_X R k).pow w.totalDegree)
    have h5 : G * X k ^ w.totalDegree - w' ∈ W := hle ((mem_pr_homog (h4.sub h1)).2 (by
      rw [map_sub, h2, e, map_mul, map_pow, eval₂Hom_X', hk, one_pow, mul_one, sub_self]; exact Ideal.zero_mem _))
    have h6 := W.add_mem h5 (h3 W hh hw)
    rw [sub_add_cancel] at h6
    exact (hp.mem_or_mem h6).resolve_right fun h => hX (hp.mem_of_pow_mem _ h)
  refine ⟨W.map (eval₂Hom c t), ⟨fun h => hX ?_, fun {a b} hab => ?_⟩, ?_⟩
  · exact (key (isHomogeneous_X R k)).1 (h ▸ Submodule.mem_top)
  · obtain ⟨N, G, h1, rfl⟩ := exists_homog' hs hk a
    obtain ⟨N', G', h1', rfl⟩ := exists_homog' hs hk b
    rw [← map_mul, key (h1.mul h1')] at hab
    rw [key h1, key h1']
    exact hp.mem_or_mem hab
  · ext g
    rw [mem_pr]
    simp only [key (homogeneousComponent_isHomogeneous _ g)]
    refine ⟨fun h => ?_, hh g⟩
    rw [← g.sum_homogeneousComponent]
    exact W.sum_mem fun d _ => h d
end ChowFormHeightComparison₂.CF.A

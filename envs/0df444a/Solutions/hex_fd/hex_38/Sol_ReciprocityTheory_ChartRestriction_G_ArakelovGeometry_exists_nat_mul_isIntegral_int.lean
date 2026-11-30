-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.exists_nat_mul_isIntegral_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T12:58:47.113138+00:00
-- url     : https://prove2.me/submissions/6860dbb0-8ed0-4f03-b225-0c2cde865a67

import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Theorems.hex_2d.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_exists_nat_mul_mem_coneRing_int_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open ReciprocityTheory.ChartRestriction.G.Geo Polynomial
variable {Ω : Type*} [Field Ω] [CharZero Ω] {κ : Type*} [Finite κ] {D : ℕ}
variable {ι : Type*}
namespace ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
theorem _root_.solution (y : ι → Ω) (a : (Polynomial Ω)) (ha : IsIntegral (coneRing ℚ y) a) :
    ∃ n : ℕ, 0 < n ∧ IsIntegral (coneRing ℤ y) ((n : (Polynomial Ω)) * a) := by

  obtain ⟨p, hpm, hp0⟩ := ha
  set P : Polynomial (Polynomial Ω) := p.map (algebraMap (coneRing ℚ y) (Polynomial Ω)) with hP
  have hPm : P.Monic := hpm.map _
  have hPa : P.eval a = 0 := by rw [hP, eval_map]; exact hp0
  have hPc : ∀ i, P.coeff i ∈ coneRing ℚ y := fun i => by
    rw [hP, coeff_map]; exact (p.coeff i).2
  obtain ⟨n, hn, hnc⟩ := exists_nat_mul_mem_coneRing_int_fin y (fun i => P.coeff i) hPc P.natDegree
  refine ⟨n, hn, ?_⟩
  set Q := P.scaleRoots (n : Polynomial Ω) with hQ
  have hQm : Q.Monic := (monic_scaleRoots_iff _).2 hPm
  have hQa : Q.eval ((n : Polynomial Ω) * a) = 0 := by
    rw [hQ, scaleRoots_eval_mul, hPa, mul_zero]
  have hQl : Q ∈ Polynomial.lifts (algebraMap (coneRing ℤ y) (Polynomial Ω)) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    have hmem : Q.coeff i ∈ coneRing ℤ y := by
      rw [hQ, coeff_scaleRoots]
      rcases lt_or_ge i P.natDegree with hi | hi
      · obtain ⟨k, hk⟩ : ∃ k, P.natDegree - i = k + 1 := ⟨P.natDegree - i - 1, by omega⟩
        rw [hk, pow_succ]
        have e : P.coeff i * ((n : Polynomial Ω) ^ k * n) =
            ((n : Polynomial Ω) * P.coeff i) * (n : Polynomial Ω) ^ k := by ring
        rw [e]
        exact mul_mem (hnc i hi) (pow_mem (natCast_mem _ _) _)
      · rw [Nat.sub_eq_zero_of_le hi, pow_zero, mul_one]
        rcases hi.lt_or_eq with hi | hi
        · rw [coeff_eq_zero_of_natDegree_lt hi]; exact zero_mem _
        · rw [← hi, hPm.coeff_natDegree]; exact one_mem _
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q, hqmap, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hQl hQm
  refine ⟨q, hqm, ?_⟩
  rw [← eval_map, hqmap]
  exact hQa
end ReciprocityTheory.ChartRestriction.G.ArakelovGeometry

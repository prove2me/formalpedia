-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.Geo.exists_isIntegralElem_linear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:23:08.978655+00:00
-- url     : https://prove2.me/submissions/8712823e-bf88-4120-bbec-23ba2061b081

import Mathlib
import Definitions.hex_69.hex_b4.Def_Lemmata_GeneralBFactMore_Imports
import Definitions.hex_ba.hex_a0.Def_Lemmata_FirstBlockLemmaA_Imports
import Definitions.hex_7b.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodD
import Theorems.hex_2d.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_subst_natDegree_le
import Theorems.hex_72.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_subst_coeff_totalDegree
import Theorems.hex_c7.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_homogeneousComponent_totalDegree_ne_zero
import Theorems.hex_82.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_eval_cons_one_ne_zero
import Theorems.hex_64.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_eval__subst_c4b20e76fad2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial
noncomputable section
variable {k : Type*} [Field k]
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution [Infinite k] {R : Type*} [CommRing R] [Algebra k R] {r : ℕ}
    (ℓ : Fin (r + 1) → R) (F : MvPolynomial (Fin (r + 1)) k) (hF : F ≠ 0) (h : aeval ℓ F = 0) :
    ∃ lam : Fin r → k, IntOver k (fun i => ℓ i.succ - lam i • ℓ 0) (ℓ 0) := by
  classical
  set d := F.totalDegree
  have hsupp : ∀ m ∈ (homogeneousComponent d F).support, Finsupp.degree m = d := by
    intro m hm
    rw [mem_support_iff, coeff_homogeneousComponent] at hm
    by_contra hne
    exact hm (if_neg hne)
  obtain ⟨lam, hlam⟩ := exists_eval_cons_one_ne_zero _ d hsupp
    (homogeneousComponent_totalDegree_ne_zero hF)
  set c := eval (Fin.cons (1 : k) lam) (homogeneousComponent d F)
  refine ⟨lam, Polynomial.C (C c⁻¹) * subst lam F, ?_, ?_⟩
  · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d ?_ ?_
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (subst_natDegree_le lam F)
    · rw [Polynomial.coeff_C_mul, subst_coeff_totalDegree, ← C_mul, inv_mul_cancel₀ hlam, C_1]
  · rw [Polynomial.eval₂_mul, eval₂_subst, h, mul_zero]
end ReciprocityTheory.ChartRestriction.G.Geo

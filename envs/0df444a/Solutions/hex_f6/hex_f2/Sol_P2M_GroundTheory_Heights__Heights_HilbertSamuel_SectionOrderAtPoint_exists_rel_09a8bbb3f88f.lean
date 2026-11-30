-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:29:51.829464+00:00
-- url     : https://prove2.me/submissions/040d3492-13e6-444b-aa47-8bf71614dc36

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Theorems.hex_01.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_pow__916e4bca2469
import Theorems.hex_a5.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_isMultiHomog_sum__40b399257e9d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_bd.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_exists_form_of_mem_chartRingZ_bd5704c6aca4
import Theorems.hex_40.hex_91.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_add_0036a05b723f
import Theorems.hex_c1.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_chartMono_3e4635141f83
import Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c4.hex_10.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_add_95ee52bfb1b9
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint
theorem _root_.solution (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) {t : Ω}
    (ht : IsIntegral (chartRingZ y c) t) {A B : MRing ι} {δ : K → ℕ} (hA : IsMultiHomog A δ)
    (hB : IsMultiHomog B δ) (htB : t * aeval y B = aeval y A) :
    ∃ (N : K → ℕ) (n : ℕ) (c' : ℕ → MRing ι),
      (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ N k) * A ^ n +
        ∑ j ∈ Finset.range n, c' j * A ^ j * B ^ (n - j) ∈ mCoordIdeal y := by
  classical
  obtain ⟨p, hpm, hp⟩ := ht
  set n := p.natDegree
  rw [hpm.as_sum] at hp
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C] at hp
  choose Nf Rf hRf hRe using fun i : ℕ =>
    LocalRep.exists_form_of_mem_chartRingZ y c hyc (p.coeff i).2
  set N : K → ℕ := ∑ i ∈ Finset.range n, Nf i
  have hN : ∀ i ∈ Finset.range n, ∀ k, Nf i k ≤ N k := by
    intro i hi k
    simp only [N, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => Nf j k) (fun _ _ => Nat.zero_le _) hi
  set P : (K → ℕ) → MRing ι := fun f => ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ f k
  refine ⟨N, n, fun i => Rf i * P (N - Nf i), ?_⟩
  refine LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (d := N + n • δ) ?_ ?_
  · refine LocalRep.isMultiHomog_add
      (LocalRep.isMultiHomog_mul (LocalRep.isMultiHomog_chartMono c N) (isMultiHomog_pow' hA n))
      (isMultiHomog_sum' _ _ fun j hj => ?_)
    have h1 := LocalRep.isMultiHomog_mul (LocalRep.isMultiHomog_mul (LocalRep.isMultiHomog_mul
      (hRf j) (LocalRep.isMultiHomog_chartMono c (N - Nf j))) (isMultiHomog_pow' hA j))
      (isMultiHomog_pow' hB (n - j))
    convert h1 using 1
    have hj' : j ≤ n := (Finset.mem_range.mp hj).le
    funext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have := hN j hj k
    have e1 : n * δ k = j * δ k + (n - j) * δ k := by
      rw [← add_mul, Nat.add_sub_cancel' hj']
    omega
  · have hsum : ∀ j ∈ Finset.range n,
        aeval y (Rf j * P (N - Nf j) * A ^ j * B ^ (n - j)) =
          (∏ k, y ⟨k, c k⟩ ^ N k) * aeval y B ^ n *
            ((algebraMap (chartRingZ y c) Ω) (p.coeff j) * t ^ j) := by
      intro j hj
      have hj' : j ≤ n := (Finset.mem_range.mp hj).le
      have hc : (algebraMap (chartRingZ y c) Ω) (p.coeff j) = ((p.coeff j : chartRingZ y c) : Ω) :=
        rfl
      simp only [P, map_mul, map_pow, map_prod, aeval_X, hRe j, ← htB, hc]
      have e2 : (∏ k, y ⟨k, c k⟩ ^ Nf j k) * ∏ k, y ⟨k, c k⟩ ^ (N - Nf j) k =
          ∏ k, y ⟨k, c k⟩ ^ N k := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [← pow_add, Pi.sub_apply, Nat.add_sub_cancel' (hN j hj k)]
      have e3 : aeval y B ^ n = aeval y B ^ j * aeval y B ^ (n - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hj']
      rw [e3, ← e2]
      ring
    have hp' : t ^ n + ∑ i ∈ Finset.range n, (algebraMap (chartRingZ y c) Ω) (p.coeff i) * t ^ i = 0 :=
      hp
    rw [map_add, map_sum, Finset.sum_congr rfl hsum, ← Finset.mul_sum]
    simp only [map_mul, map_pow, map_prod, aeval_X, ← htB]
    rw [mul_pow]
    linear_combination ((∏ k, y ⟨k, c k⟩ ^ N k) * aeval y B ^ n) * hp'
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionOrderAtPoint

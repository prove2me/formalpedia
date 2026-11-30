-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_LiftBlockSections_secM_le_chartLat_ae09cfc7d1a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:45.42557+00:00
-- url     : https://prove2.me/submissions/1c3be7ee-8d0c-416d-971d-b191a5676a42

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_5f.hex_33.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockSections
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_3f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_one_mem_6f2b172e439a
import Theorems.hex_df.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_pow_7eb30ff1a3f0
import Theorems.hex_32.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_prod_d583a8fe1b3b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.LiftBlockSections
theorem _root_.solution [DecidableEq K] {r : ℕ} (y : (Σ k, ι k) → Ω) (v : Fin r → Ω) (b : K → ℤ)
    (hv : ∀ j, v j ∈ chartLat y b 1) (n : ℕ) :
    secM (addBlock y v) (blockDeg (none : Option K) n) ≤ chartLat y (n • b) 1 := by
  classical
  intro s hs
  have hle : Submodule.span ℤ {s | ∃ g : MRing (addIdx ι r), IsMultiHomog g (blockDeg (none : Option K) n) ∧
      aeval (addBlock y v) g = s} ≤ (chartLat y (n • b) 1).toIntSubmodule := by
    rw [Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    show aeval (addBlock y v) g ∈ chartLat y (n • b) 1
    rw [g.as_sum, map_sum]
    refine AddSubgroup.sum_mem _ fun m hm => ?_
    have hold : ∀ (k : K) (i : ι k), m ⟨some k, i⟩ = 0 := by
      intro k i
      have h := hg m hm (some k)
      simp only [blockDeg, reduceCtorEq, if_false] at h
      exact Finset.sum_eq_zero_iff.mp h i (Finset.mem_univ _)
    have htot : ∑ p ∈ m.support, m p = n := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => Finsupp.notMem_support_iff.mp hp),
        Fintype.sum_sigma, Fintype.sum_option]
      have h0 := hg m hm none
      simp only [blockDeg, if_true] at h0
      have h1 : ∑ k : K, ∑ i : addIdx ι r (some k), m ⟨some k, i⟩ = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun i _ => hold k i
      rw [h0, h1, add_zero]
    have hprod : m.prod (fun p e => addBlock y v p ^ e) ∈ chartLat y (n • b) 1 := by
      have h := LiftBirationalAmple.chartLat_prod (y := y) m.support (fun p => addBlock y v p ^ m p)
        (fun p => m p • b) (fun p _ => by
          rcases p with ⟨_ | k, i⟩
          · exact LiftBirationalAmple.chartLat_pow (hv i) _
          · simp only [hold k i, pow_zero, zero_smul]
            exact LiftBirationalAmple.chartLat_one_mem)
      rwa [← Finset.sum_smul, htot] at h
    rw [aeval_monomial, algebraMap_int_eq, eq_intCast, ← zsmul_eq_mul]
    exact AddSubgroup.zsmul_mem _ hprod _
  exact hle hs
end GroundTheory.Heights₂.Heights.Targets.LiftBlockSections

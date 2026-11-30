-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_setIntegral_locDens_le_mInt_36a9c9588ec2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:44.89403+00:00
-- url     : https://prove2.me/submissions/b220d633-33c4-4a1b-990a-eef75d92cfad

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5b.hex_07.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureB
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_ee.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_IntegrableOfTendstoOfIntegralLe
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_62.hex_1c.Thm_ReciprocityTheory_AnForm_M_image_closed_compact
import Theorems.hex_09.hex_c7.Thm_ReciprocityTheory_AnForm_M_integrableOn_target_of_closed
import Theorems.hex_7d.hex_8c.Thm_ReciprocityTheory_AnForm_M_locDens_nonneg_of_psh
import Theorems.hex_78.hex_c8.Thm_ReciprocityTheory_AnForm_M_mIntEq
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_cf.hex_09.Thm_ReciprocityTheory_AnForm_M_mIntLocalize
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (hessC)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh locDens mInt MIntegrable)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution [CompactSpace X] [T2Space X] (A : FinHolAtlas D X)
    (Ψ : Fin D → LocPot X) (hΨ : ∀ i, IsPotential A (Ψ i)) (hpsh : ∀ i, IsPsh A (Ψ i))
    (j : Fin A.n) (K : Set (Fin D → ℂ)) (hKt : K ⊆ (A.chart j).target) (hK : IsCompact K) :
    ∫ y in K, locDens A Ψ j y ≤ mInt A Ψ (fun _ => 1) := by
  have hKc : IsCompact ((A.chart j).symm '' K) :=
    hK.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hKt)
  have hKs : (A.chart j).symm '' K ⊆ (A.chart j).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (A.chart j).map_target (hKt hy)
  obtain ⟨U, hU, hKU, hUs⟩ := normal_exists_closure_subset hKc.isClosed (A.chart j).open_source hKs
  obtain ⟨f, hf1, hf0, -, hf01⟩ := exists_continuous_one_zero_of_isCompact hKc hU.isClosed_compl
    (disjoint_compl_right.mono_left hKU)
  have hts : tsupport f ⊆ (A.chart j).source := by
    refine (closure_mono fun x hx => ?_).trans hUs
    by_contra h
    exact hx (hf0 h)
  have hint : MIntegrable A Ψ f := ReciprocityTheory.AnForm.M.mIntegrableCont A Ψ hΨ f f.continuous
  have hint' : MIntegrable A Ψ (fun x => 1 - f x) :=
    ReciprocityTheory.AnForm.M.mIntegrableCont A Ψ hΨ _ (continuous_const.sub f.continuous)
  have hne := ReciprocityTheory.AnForm.M.existsPartition A
  have hloc : mInt A Ψ f = ∫ y in (A.chart j).target, f ((A.chart j).symm y) * locDens A Ψ j y := by
    rw [ReciprocityTheory.AnForm.M.mIntEq A hne.some Ψ hΨ f hint]
    exact ReciprocityTheory.AnForm.M.mIntLocalize A hne.some Ψ hΨ j f hts hint
  have hT : IntegrableOn (fun y => f ((A.chart j).symm y) * locDens A Ψ j y) (A.chart j).target := by
    obtain ⟨hc, hsub⟩ := ReciprocityTheory.AnForm.M.image_closed_compact (A.chart j) (isClosed_tsupport f) hts
    refine ReciprocityTheory.AnForm.M.integrableOn_target_of_closed (A.chart j) (Z := tsupport f)
      (fun y _ hy => ?_) (hint j _ hsub hc)
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have h1 : ∫ y in K, locDens A Ψ j y ≤ mInt A Ψ f := by
    rw [hloc]
    calc ∫ y in K, locDens A Ψ j y
        = ∫ y in K, f ((A.chart j).symm y) * locDens A Ψ j y := by
          refine setIntegral_congr_fun hK.measurableSet fun y hy => ?_
          simp [hf1 ⟨y, hy, rfl⟩]
      _ ≤ _ := by
          refine setIntegral_mono_set hT ?_ hKt.eventuallyLE
          filter_upwards [ae_restrict_mem (A.chart j).open_target.measurableSet] with y hy
          exact mul_nonneg (hf01 _).1
            (ReciprocityTheory.AnForm.M.locDens_nonneg_of_psh A Ψ hΨ hpsh j hy)
  have h2 := ReciprocityTheory.AnForm.M.mIntLinear A Ψ hΨ 1 _ _ hint hint'
  have h3 : (fun x => 1 * f x + (1 - f x)) = fun _ : X => (1 : ℝ) := funext fun x => by ring
  rw [h3] at h2
  have h4 := ReciprocityTheory.AnForm.M.mIntNonneg A Ψ hΨ hpsh (fun x => 1 - f x)
    fun x => sub_nonneg.2 (hf01 x).2
  linarith
end GroundTheory.Heights₂.Heights.AnalyticLimit

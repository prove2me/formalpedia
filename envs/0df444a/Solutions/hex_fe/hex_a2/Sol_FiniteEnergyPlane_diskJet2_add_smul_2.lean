-- Prove2me | solution 2 for FiniteEnergyPlane.diskJet2_add_smul
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T21:38:55.940201+00:00
-- url     : https://prove2.me/submissions/865ea3e6-030f-490a-971e-e30d66080d3c

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting

open MeasureTheory Metric FiniteEnergyPlane Topology
open scoped ContDiff ENNReal

theorem solution (f g : ℂ → V 1) (hf : ContDiffOn ℝ ∞ f (closedBall 0 1))
    (hg : ContDiffOn ℝ ∞ g (closedBall 0 1)) (a b : ℝ) :
    diskJet2 (a • f + b • g) = a • diskJet2 f + b • diskJet2 g := by
  have huniq : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
    uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1)
      ⟨0, interior_maximal ball_subset_closedBall isOpen_ball (by simp)⟩
  haveI : IsFiniteMeasure diskMeasure := ⟨by
    rw [diskMeasure, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  have memLp_of_continuousOn : ∀ {φ : ℂ → V 1}, ContinuousOn φ (closedBall 0 1) →
      MemLp φ 4 diskMeasure := by
    intro φ hφ
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hφ
    refine MemLp.of_bound ?_ C ?_
    · exact hφ.aestronglyMeasurable_of_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
        measurableSet_ball ball_subset_closedBall
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact hC x (ball_subset_closedBall hx)
  have hfmem : MemLp f 4 diskMeasure := memLp_of_continuousOn hf.continuousOn
  have hgmem : MemLp g 4 diskMeasure := memLp_of_continuousOn hg.continuousOn
  have memLp_iter : ∀ {m : ℕ} {u : ℂ → V 1}, ContDiffOn ℝ ∞ u (closedBall 0 1) →
      MemLp (iteratedFDeriv ℝ m u) 4 diskMeasure := by
    intro m u hu
    have hm : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
    have hcontW : ContinuousOn (iteratedFDerivWithin ℝ m u (closedBall 0 1))
        (closedBall 0 1) :=
      hu.continuousOn_iteratedFDerivWithin hm huniq
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcontW
    have heq : ∀ x ∈ ball (0 : ℂ) 1,
        iteratedFDeriv ℝ m u x = iteratedFDerivWithin ℝ m u (closedBall 0 1) x := by
      intro x hx
      have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
        mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
      have hAt : ContDiffAt ℝ m u x := (hu.contDiffAt hnhds).of_le hm
      exact (iteratedFDerivWithin_eq_iteratedFDeriv huniq hAt
        (ball_subset_closedBall hx)).symm
    have haesm : AEStronglyMeasurable (iteratedFDeriv ℝ m u) diskMeasure := by
      refine (hcontW.aestronglyMeasurable_of_subset_isCompact
        (isCompact_closedBall (0 : ℂ) 1) measurableSet_ball
        ball_subset_closedBall).congr ?_
      exact (ae_restrict_mem measurableSet_ball).mono fun x hx => (heq x hx).symm
    refine MemLp.of_bound haesm C ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [heq x hx]
    exact hC x (ball_subset_closedBall hx)
  have hf1 : MemLp (iteratedFDeriv ℝ 1 f) 4 diskMeasure := memLp_iter hf
  have hg1 : MemLp (iteratedFDeriv ℝ 1 g) 4 diskMeasure := memLp_iter hg
  have hf2 : MemLp (iteratedFDeriv ℝ 2 f) 4 diskMeasure := memLp_iter hf
  have hg2 : MemLp (iteratedFDeriv ℝ 2 g) 4 diskMeasure := memLp_iter hg
  have hsm : ContDiffOn ℝ ∞ (a • f + b • g) (closedBall 0 1) :=
    (hf.const_smul a).add (hg.const_smul b)
  have hfgmem : MemLp (a • f + b • g) 4 diskMeasure :=
    (hfmem.const_smul a).add (hgmem.const_smul b)
  have hfg1mem : MemLp (iteratedFDeriv ℝ 1 (a • f + b • g)) 4 diskMeasure :=
    memLp_iter hsm
  have hfg2mem : MemLp (iteratedFDeriv ℝ 2 (a • f + b • g)) 4 diskMeasure :=
    memLp_iter hsm
  have toLp_eq : ∀ {X : Type} [NormedAddCommGroup X] {φ : ℂ → X}
      (hφ : MemLp φ 4 diskMeasure), diskLpOrZero φ = hφ.toLp φ := by
    intro X _ φ hφ
    simp only [diskLpOrZero, dif_pos hφ]
  have hae : ∀ m : ℕ, iteratedFDeriv ℝ m (a • f + b • g) =ᵐ[diskMeasure]
      (a • iteratedFDeriv ℝ m f + b • iteratedFDeriv ℝ m g) := by
    intro m
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 x :=
      mem_nhds_iff.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball, hx⟩
    have hm : (m : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) := by exact_mod_cast le_top
    have hfAt : ContDiffAt ℝ m f x := (hf.contDiffAt hnhds).of_le hm
    have hgAt : ContDiffAt ℝ m g x := (hg.contDiffAt hnhds).of_le hm
    have hfAt' : ContDiffAt ℝ m (a • f) x := hfAt.const_smul a
    have hgAt' : ContDiffAt ℝ m (b • g) x := hgAt.const_smul b
    rw [iteratedFDeriv_add_apply hfAt' hgAt',
      iteratedFDeriv_const_smul_apply hfAt, iteratedFDeriv_const_smul_apply hgAt]
    simp only [Pi.add_apply, Pi.smul_apply]
  have hae1 := hae 1
  have hae2 := hae 2
  have hcomp0 : diskLpOrZero (a • f + b • g) =
      a • diskLpOrZero f + b • diskLpOrZero g := by
    rw [toLp_eq hfgmem, toLp_eq hfmem, toLp_eq hgmem]
    exact (MemLp.toLp_add (hfmem.const_smul a) (hgmem.const_smul b)).trans
      (by rw [MemLp.toLp_const_smul, MemLp.toLp_const_smul])
  have hcomp1 : diskLpOrZero (iteratedFDeriv ℝ 1 (a • f + b • g)) =
      a • diskLpOrZero (iteratedFDeriv ℝ 1 f) +
        b • diskLpOrZero (iteratedFDeriv ℝ 1 g) := by
    rw [toLp_eq hfg1mem, toLp_eq hf1, toLp_eq hg1]
    refine (MemLp.toLp_congr hfg1mem ((hf1.const_smul a).add (hg1.const_smul b)) hae1).trans ?_
    exact (MemLp.toLp_add (hf1.const_smul a) (hg1.const_smul b)).trans
      (congrArg₂ (· + ·) (MemLp.toLp_const_smul a hf1) (MemLp.toLp_const_smul b hg1))
  have hcomp2 : diskLpOrZero (iteratedFDeriv ℝ 2 (a • f + b • g)) =
      a • diskLpOrZero (iteratedFDeriv ℝ 2 f) +
        b • diskLpOrZero (iteratedFDeriv ℝ 2 g) := by
    rw [toLp_eq hfg2mem, toLp_eq hf2, toLp_eq hg2]
    refine (MemLp.toLp_congr hfg2mem ((hf2.const_smul a).add (hg2.const_smul b)) hae2).trans ?_
    exact (MemLp.toLp_add (hf2.const_smul a) (hg2.const_smul b)).trans
      (congrArg₂ (· + ·) (MemLp.toLp_const_smul a hf2) (MemLp.toLp_const_smul b hg2))
  unfold diskJet2
  refine Prod.ext hcomp0 (Prod.ext ?_ ?_) <;>
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add]
  · exact hcomp1
  · exact hcomp2

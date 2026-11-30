-- Prove2me | solution 1 for Kyprianou.Ch06.runningMaximumAdaptedComplete
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:25:59.121688+00:00
-- url     : https://prove2.me/submissions/a17e0e7c-3428-4c4f-948a-2a473da6c60d

import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- The nonnegative prefix supremum is adapted to a complete adapted filtration. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ)
    (hF : IsFiltration F)
    (hComplete : ∀ t A, P A = 0 → @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t, @Measurable Omega ℝ (F t) inferInstance (X t))
    (hpath : ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) ∧
      ∀ t, BddAbove ((fun s => X s w) '' Icc 0 t)) :
    ∀ t, @Measurable Omega NNReal (F t) inferInstance
      (fun w => (runningMaximum X t w).toNNReal) := by
  intro t
  let g (q : ℚ) (w : Omega) :=
    if 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)
    then ENNReal.ofReal (X (Real.toNNReal (q:ℝ)) w) else 0
  let G (w : Omega) := (max (ENNReal.ofReal (X t w)) (⨆ q : ℚ, g q w)).toNNReal
  have hg (q : ℚ) : @Measurable Omega ENNReal (F t) inferInstance (g q) := by
    by_cases hq : 0 ≤ (q:ℝ) ∧ (q:ℝ) ≤ (t:ℝ)
    · simp only [g,hq,if_true]
      have hqt : Real.toNNReal (q:ℝ) ≤ t := NNReal.coe_le_coe.mp
        (by rw [Real.coe_toNNReal _ hq.1]; exact hq.2)
      exact ((hAdapted _).mono (hF.1 hqt) le_rfl).ennreal_ofReal
    · simp only [g,hq,if_false]
      exact measurable_const
  have hG : @Measurable Omega NNReal (F t) inferInstance G :=
    ((hAdapted t).ennreal_ofReal.max (Measurable.iSup hg)).ennreal_toNNReal
  have heq : ∀ᵐ w ∂P, G w = (runningMaximum X t w).toNNReal := by
    filter_upwards [hpath] with w hw
    obtain ⟨h0,hr,hb⟩ := hw
    let M := runningMaximum X t w
    have hM : 0 ≤ M := by
      change 0 ≤ sSup ((fun s => X s w) '' Icc 0 t)
      rw [← h0]
      exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hu : max (ENNReal.ofReal (X t w)) (⨆ q : ℚ, g q w) = ENNReal.ofReal M := by
      apply le_antisymm
      · apply max_le
        · exact ENNReal.ofReal_le_ofReal (le_csSup (hb t) ⟨t,⟨zero_le,le_rfl⟩,rfl⟩)
        · apply iSup_le
          intro q
          dsimp [g]
          split_ifs with hq
          · exact ENNReal.ofReal_le_ofReal (le_csSup (hb t)
              ⟨Real.toNNReal (q:ℝ),⟨zero_le,NNReal.coe_le_coe.mp
                (by rw [Real.coe_toNNReal _ hq.1]; exact hq.2)⟩,rfl⟩)
          · exact zero_le
      · by_contra! hbad
        have hfinit := ne_top_of_lt hbad
        have hreal := (ENNReal.lt_ofReal_iff_toReal_lt hfinit).mp hbad
        obtain ⟨c,hc,hcM⟩ := exists_between hreal
        have hc0 := ENNReal.toReal_nonneg.trans_lt hc
        obtain ⟨_,⟨u,hu,rfl⟩,hcu⟩ := (lt_csSup_iff (hb t)
          ⟨X 0 w,0,⟨le_rfl,zero_le⟩,rfl⟩).mp hcM
        have hC : ENNReal.ofReal c ≤ max (ENNReal.ofReal (X t w)) (⨆ q : ℚ, g q w) := by
          rcases lt_or_eq_of_le hu.2 with hut | hut
          · have he : ∀ᶠ v in nhdsWithin u (Ici u), c < X v w :=
              (hr u).tendsto (eventually_gt_nhds hcu)
            obtain ⟨eps,heps,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
            obtain ⟨q,hqu,hqb⟩ := exists_rat_btwn
              (lt_min (show (u:ℝ) < (u:ℝ)+eps by linarith)
                (NNReal.coe_lt_coe.mpr hut))
            have hq : 0 ≤ (q:ℝ) := u.coe_nonneg.trans hqu.le
            let v := Real.toNNReal (q:ℝ)
            have hv : (v:ℝ) = (q:ℝ) := Real.coe_toNNReal _ hq
            have huv : u ≤ v := NNReal.coe_le_coe.mp (by rw [hv]; exact hqu.le)
            have hd : dist v u < eps := by
              rw [NNReal.dist_eq,hv,abs_of_nonneg (sub_nonneg.mpr hqu.le)]
              linarith [min_le_left ((u:ℝ)+eps) (t:ℝ)]
            have hval := hsub ⟨hd,huv⟩
            have hq' : (q:ℝ) ≤ (t:ℝ) := hqb.le.trans (min_le_right _ _)
            exact (ENNReal.ofReal_le_ofReal hval.le).trans
              ((show ENNReal.ofReal (X v w) = g q w by dsimp only [g,v]; rw [if_pos ⟨hq,hq'⟩]).le.trans
                ((le_iSup (fun r : ℚ => g r w) q).trans (le_max_right _ _)))
          · subst u
            exact (ENNReal.ofReal_le_ofReal hcu.le).trans (le_max_left _ _)
        exact (not_le_of_gt ((ENNReal.lt_ofReal_iff_toReal_lt hfinit).mpr hc)) hC
    change (max (ENNReal.ofReal (X t w)) (⨆ q : ℚ, g q w)).toNNReal = M.toNNReal
    rw [hu]
    rfl
  intro A hA
  let B := G ⁻¹' A
  let C := (fun w => (runningMaximum X t w).toNNReal) ⁻¹' A
  have hBC : B =ᵐ[P] C := heq.mono fun w hw => by change (G w ∈ A) = (_ ∈ A); rw [hw]
  have h1 : P (C \ B) = 0 := by
    have h : ∀ᵐ w ∂P, w ∉ C \ B := hBC.mono fun w hw => by
      change (w ∈ B) = (w ∈ C) at hw
      simp [Set.mem_sdiff,hw]
    change P {w | w ∈ C \ B} = 0
    simpa only [not_not] using ae_iff.mp h
  have h2 : P (B \ C) = 0 := by
    have h : ∀ᵐ w ∂P, w ∉ B \ C := hBC.mono fun w hw => by
      change (w ∈ B) = (w ∈ C) at hw
      simp [Set.mem_sdiff,hw]
    change P {w | w ∈ B \ C} = 0
    simpa only [not_not] using ae_iff.mp h
  change @MeasurableSet Omega (F t) C
  rw [show C = (B \ (B \ C)) ∪ (C \ B) by ext w; simp; tauto]
  exact @MeasurableSet.union _ (F t) _ _
    (@MeasurableSet.diff _ (F t) _ _ (hG hA) (hComplete t _ h2))
    (hComplete t _ h1)

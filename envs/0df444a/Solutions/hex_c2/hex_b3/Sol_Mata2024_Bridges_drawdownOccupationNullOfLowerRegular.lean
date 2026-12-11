-- Prove2me | solution 1 for Mata2024.Bridges.drawdownOccupationNullOfLowerRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:42:14.531552+00:00
-- url     : https://prove2.me/submissions/578b2dbc-2d51-45fa-9eb8-de6a43e46bd2

import Theorems.hex_43.hex_85.Thm_Mata2024_Bridges_drawdownPositiveLevelOccupationNull
import Theorems.hex_b3.hex_6b.Thm_Mata2024_Bridges_equalMeshDrawdownPositiveOfLowerRegular
import Theorems.hex_d2.hex_ef.Thm_Mata2024_Bridges_lowerRegularNotCompoundPoisson
import Theorems.hex_a5.hex_ee.Thm_Kyprianou_Ch06_Bridges_nonCompoundRealLevyFixedLevelAlmostEveryTimeV2
import Theorems.hex_f0.hex_73.Thm_Noba2021_Bridges_realLevyLawAdapter
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hReg : ∀ᵐ ω ∂P, Noba2021.firstBelow M.X 0 ω = 0)
    (D : ℝ≥0→Ω→ℝ) (haD : Adapted F D)
    (hmD : Measurable (fun z : Ω×ℝ => D z.2.toNNReal z.1))
    (hD : ∀ᵐ ω ∂P, ∀ t,D t ω = LevyExtrema.SBA.runSup (fun u => M.X u ω) t-M.X t ω)
    (a : ℝ) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), D t.toNNReal ω ≠ a := by
  rcases lt_trichotomy a 0 with hn | hz | hp
  · filter_upwards [hD,M.levy.cadlag_ae] with ω ho hc
    exact Eventually.of_forall (fun t h => hn.not_ge (h ▸ by
      rw [ho t.toNNReal]
      exact sub_nonneg.mpr ((Noba2021.Bridges.runningSupForCadlag (fun t => M.X t ω) hc
        (congrFun M.levy.start_zero ω)).2.1 _).1))
  · subst a
    let μ := volume.restrict (Ici (0:ℝ))
    have ht : ∀ᵐ t : ℝ ∂μ, 0 < t := by
      have hn : ∀ᵐ t : ℝ ∂μ, t ≠ 0 :=
        ae_restrict_of_ae ((Set.countable_singleton (0:ℝ)).ae_notMem volume)
      filter_upwards [hn,ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t hn ht
      exact lt_of_le_of_ne ht hn.symm
    have H : ∀ᵐ t : ℝ ∂μ, ∀ᵐ ω ∂P, D t.toNNReal ω ≠ 0 := by
      filter_upwards [ht] with t ht
      exact (Mata2024.Bridges.equalMeshDrawdownPositiveOfLowerRegular M hReg D
        (fun s => (haD s).mono (F.le s) le_rfl) hD t.toNNReal (Real.toNNReal_pos.mpr ht)).mono
        (fun _ hw => hw.ne')
    exact (Measure.ae_ae_comm (measurableSet_eq_fun hmD measurable_const).compl).mpr H
  · have hNon := Mata2024.Bridges.lowerRegularNotCompoundPoisson M hReg
    have hLevel := Kyprianou.Ch06.Bridges.nonCompoundRealLevyFixedLevelAlmostEveryTimeV2 P M.X
      (Noba2021.Bridges.realLevyLawAdapter M) hNon
    exact Mata2024.Bridges.drawdownPositiveLevelOccupationNull M hLevel D haD hD a hp

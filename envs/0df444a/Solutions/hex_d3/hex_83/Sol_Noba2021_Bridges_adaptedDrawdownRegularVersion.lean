-- Prove2me | solution 1 for Noba2021.Bridges.adaptedDrawdownRegularVersion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:04:37.938538+00:00
-- url     : https://prove2.me/submissions/ff7e7f08-a412-445b-9d47-3a4402dc3f89

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_db.hex_7f.Thm_Noba2021_Bridges_runningSupForCadlag
import Theorems.hex_c0.hex_ba.Thm_Noba2021_Bridges_measurableEverywhereCompactPathSup
import Theorems.hex_6f.hex_a7.Thm_Noba2021_Bridges_cadlagCompactBound
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) :
    ∃ D : ℝ≥0 → Ω → ℝ,
      Adapted F D ∧
      (∀ ω t, ContinuousWithinAt (fun s => D s ω) (Ici t) t) ∧
      (∀ ω T, ∃ B, ∀ t ≤ T, D t ω ≤ B) ∧
      (∀ᵐ ω ∂P, ∀ t, D t ω = Kyprianou.Ch03.reflectedSup M.X 0 t ω) := by
  obtain ⟨Z,hZa,hZ0,hZ,hZe⟩ := Noba2021.Bridges.adaptedCadlagModification M
  let S (t : ℝ≥0) (ω : Ω) := LevyExtrema.SBA.runSup (fun s => Z s ω) t
  let D (t : ℝ≥0) (ω : Ω) := S t ω-Z t ω
  let Y (t : ℝ≥0) (ω : Ω) := max 0 (Z t ω)
  have hZm (t : ℝ≥0) : Measurable (Z t) := (hZa t).mono (F.le t) le_rfl
  have hb (ω : Ω) (T : ℝ≥0) : BddAbove ((fun s => |Y s ω|) '' Icc 0 T) := by
    obtain ⟨C,hC,h⟩ := Noba2021.Bridges.cadlagCompactBound _ (hZ ω) T
    refine ⟨C,?_⟩
    rintro z ⟨s,hs,rfl⟩
    change |Y s ω| ≤ C
    rw [abs_of_nonneg (show 0 ≤ Y s ω from le_max_left _ _)]
    exact max_le hC ((le_abs_self _).trans (h s hs.2))
  have hS (ω : Ω) := Noba2021.Bridges.runningSupForCadlag _ (hZ ω) (congrFun hZ0 ω)
  have he (ω : Ω) (t : ℝ≥0) : S t ω =
      LevyExtrema.SBA.runSup (fun s => |Y s ω|) t := by
    obtain ⟨C,_,hC⟩ := Noba2021.Bridges.cadlagCompactBound _ (hZ ω) t
    have hu : BddAbove ((fun s => Z s ω) '' Icc 0 t) :=
      ⟨C,fun _ ⟨s,hs,h⟩ => h ▸ (le_abs_self _).trans (hC s hs.2)⟩
    change sSup ((fun s => Z s ω) '' Icc 0 t) = sSup ((fun s => |Y s ω|) '' Icc 0 t)
    have hne : ((fun s => Z s ω) '' Icc 0 t).Nonempty :=
      ⟨Z 0 ω,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
    have hne' : ((fun s => |Y s ω|) '' Icc 0 t).Nonempty :=
      ⟨|Y 0 ω|,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩
    apply le_antisymm
    · apply csSup_le hne
      rintro z ⟨s,hs,rfl⟩
      change Z s ω ≤ _
      exact (le_max_right 0 (Z s ω)).trans ((le_abs_self (Y s ω)).trans (le_csSup (hb ω t) ⟨s,hs,rfl⟩))
    · apply csSup_le hne'
      rintro z ⟨s,hs,rfl⟩
      change |Y s ω| ≤ _
      rw [abs_of_nonneg (show 0 ≤ Y s ω from le_max_left _ _)]
      exact max_le ((hS ω).2.1 t).2 (le_csSup hu ⟨s,hs,rfl⟩)
  refine ⟨D,?_,?_,?_,?_⟩
  · intro t
    let V (s : ℝ≥0) (ω : Ω) := Y (min s t) ω
    have hVm (s : ℝ≥0) : Measurable[F t] (V s) :=
      measurable_const.max ((hZa _).mono (F.mono (min_le_right s t)) le_rfl)
    have hVc (ω : Ω) (s : ℝ≥0) : ContinuousWithinAt (fun u => V u ω) (Ici s) s := by
      have hh : ContinuousWithinAt (fun u : ℝ≥0 => min u t) (Ici s) s :=
        (continuous_id.min continuous_const).continuousWithinAt
      have hmap : MapsTo (fun u : ℝ≥0 => min u t) (Ici s) (Ici (min s t)) :=
        fun u hu => show min s t ≤ min u t from min_le_min hu le_rfl
      have hY : ContinuousWithinAt (fun u => Y u ω) (Ici (min s t)) (min s t) :=
        continuousWithinAt_const.max ((hZ ω (min s t)).1)
      exact hY.comp (f := fun u : ℝ≥0 => min u t) hh hmap
    have hSame (ω : Ω) : ((fun s => |V s ω|) '' Icc 0 t) = ((fun s => |Y s ω|) '' Icc 0 t) := by
      apply Set.image_congr
      intro s hs
      simp only [V,min_eq_left hs.2]
    have hVb (ω : Ω) : BddAbove ((fun s => |V s ω|) '' Icc 0 t) := hSame ω ▸ hb ω t
    have h := @Noba2021.Bridges.measurableEverywhereCompactPathSup Ω (F t) V t hVm hVc hVb
    have hSt : Measurable[F t] (S t) := by
      convert h using 1
      funext ω
      rw [he ω t]
      unfold LevyExtrema.SBA.runSup
      rw [hSame]
    exact hSt.sub (hZa t)
  · intro ω t
    exact ((hS ω).2.2 t).sub ((hZ ω t).1)
  · intro ω T
    obtain ⟨B,hB,h⟩ := Noba2021.Bridges.cadlagCompactBound _ (hZ ω) T
    have hST : S T ω ≤ B := by
      apply csSup_le (show ((fun s => Z s ω) '' Icc 0 T).Nonempty from ⟨Z 0 ω,⟨0,⟨bot_le,bot_le⟩,rfl⟩⟩)
      rintro z ⟨s,hs,rfl⟩
      exact (le_abs_self _).trans (h s hs.2)
    refine ⟨2*B,fun t ht => ?_⟩
    have hp : S t ω ≤ B := ((hS ω).1 ht).trans hST
    have hq := (abs_le.mp (h t ht)).1
    dsimp [D]
    linarith
  · filter_upwards [hZe] with ω ho
    intro t
    have H : (fun s => Z s ω) = (fun s => M.X s ω) := funext ho
    dsimp [D,S,Kyprianou.Ch03.reflectedSup]
    rw [H,ho]
    have hn := ((hS ω).2.1 t).2
    have hs0 : 0 ≤ LevyExtrema.SBA.runSup (fun s => M.X s ω) t := H ▸ hn
    rw [max_eq_right hs0]

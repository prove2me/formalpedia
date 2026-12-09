-- Prove2me | solution 1 for Noba2021.Bridges.positiveBarrierExistence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:24:55.593012+00:00
-- url     : https://prove2.me/submissions/2b565bec-a6db-4eee-b149-4704efa4f871

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_86.hex_87.Thm_Noba2021_Bridges_adaptedCadlagModification
import Theorems.hex_70.hex_17.Thm_Noba2021_Bridges_initialAtomPathHyp
import Theorems.hex_0f.hex_e8.Thm_Noba2021_Bridges_positiveWidthReflectionPath
import Theorems.hex_43.hex_34.Thm_Noba2021_Bridges_negativeTimeRegulatorZero
import Theorems.hex_ba.hex_48.Thm_Noba2021_Bridges_atomStieltjesBridge
import Theorems.hex_23.hex_ff.Thm_Noba2021_Bridges_cappedFiltrationCoordinate
import Theorems.hex_36.hex_ff.Thm_Noba2021_Bridges_distinctContactWithoutMeasurablePath
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (a x : ℝ) (ha : 0 < a) :
    ∃ π : Policy Ω, IsBarrier M a x π := by
  classical
  obtain ⟨Z,hZa,_,hZc,hZX⟩ := Noba2021.Bridges.adaptedCadlagModification M
  let y (ω : Ω) (s : ℝ) := if s < 0 then 0 else x + Z s.toNNReal ω
  have hy (ω : Ω) : PathHyp (y ω) a :=
    Noba2021.Bridges.initialAtomPathHyp (fun t => Z t ω) (hZc ω) x a ha
  have hh (ω : Ω) := Noba2021.Bridges.positiveWidthReflectionPath (y ω) a (hy ω)
  choose U L hU hL hUs hLs using fun ω => (hh ω).2
  have hB (ω : Ω) (s : ℝ) : y ω s - U ω s + L ω s ∈ Icc 0 a := by
    simpa only [hU ω, hL ω] using (hh ω).1 s
  have hu0 (ω : Ω) (s : ℝ) (hs : s < 0) : U ω s = 0 := by
    simpa only [hU ω] using
      (Noba2021.Bridges.negativeTimeRegulatorZero (y ω) a (hy ω).neg s hs).1
  have hl0 (ω : Ω) (s : ℝ) (hs : s < 0) : L ω s = 0 := by
    simpa only [hL ω] using
      (Noba2021.Bridges.negativeTimeRegulatorZero (y ω) a (hy ω).neg s hs).2
  let π : Policy Ω := ⟨fun t ω => U ω (t : ℝ), fun t ω => L ω (t : ℝ)⟩
  have hm (t : ℝ≥0) : Measurable[F t] (π.L t) ∧ Measurable[F t] (π.R t) := by
    have hmy (s : ℝ) (hs : s ≤ (t : ℝ)) : Measurable[F t] (fun ω => y ω s) := by
      by_cases h : s < 0
      · simpa only [y,if_pos h] using (measurable_const (a := (0 : ℝ)))
      · have ht' : s.toNNReal ≤ t := by simpa using Real.toNNReal_mono hs
        simpa only [y,if_neg h,Pi.add_def] using
          measurable_const.add ((hZa s.toNNReal).mono (F.mono ht') le_rfl :
            Measurable[F t] (Z s.toNNReal))
    have h := @Noba2021.Bridges.cappedFiltrationCoordinate Ω (F t) y a (t : ℝ) t.coe_nonneg hy hmy
    have hUl : π.L t = (fun ω => Lst (y ω) a (t : ℝ)) := funext fun ω => congrFun (hU ω) _
    have hLl : π.R t = (fun ω => Rst (y ω) a (t : ℝ)) := funext fun ω => congrFun (hL ω) _
    rw [hUl,hLl]
    exact h
  have hreg (A : StieltjesFunction ℝ) :
      ∀ t : ℝ≥0, ContinuousWithinAt (fun s : ℝ≥0 => A (s : ℝ)) (Ici t) t := by
    intro t
    exact (A.right_continuous (t : ℝ)).comp NNReal.continuous_coe.continuousWithinAt
      (fun _ hs => by exact_mod_cast hs)
  have hp : IsPolicy (P:=P) (F:=F) π := by
    refine ⟨fun t => (hm t).1,fun t => (hm t).2,Eventually.of_forall (fun ω => ?_)⟩
    refine ⟨fun _ _ h => (U ω).mono (by exact_mod_cast h),
      fun _ _ h => (L ω).mono (by exact_mod_cast h),?_,?_,hreg (U ω),hreg (L ω)⟩
    · simpa [π,hu0 ω (-1) (by norm_num)] using (U ω).mono (show (-1:ℝ) ≤ 0 by norm_num)
    · simpa [π,hl0 ω (-1) (by norm_num)] using (L ω).mono (show (-1:ℝ) ≤ 0 by norm_num)
  refine ⟨π,hp,?_⟩
  filter_upwards [hZX] with ω hω
  have hBal (s : ℝ) (hs : 0 ≤ s) :
      reserve M x π s.toNNReal ω = y ω s - U ω s + L ω s := by
    simp [reserve,π,y,not_lt.mpr hs,Real.coe_toNNReal s hs,hω]
  have hUμ := Noba2021.Bridges.atomStieltjesBridge (U ω) (hu0 ω)
  have hLμ := Noba2021.Bridges.atomStieltjesBridge (L ω) (hl0 ω)
  have hd := Noba2021.Bridges.distinctContactWithoutMeasurablePath
    (U ω).measure (L ω).measure (fun s => y ω s - U ω s + L ω s) a ha (hB ω)
    hUμ.2 hLμ.2 (by simpa only [hU ω,hL ω] using hUs ω)
    (by simpa only [hU ω,hL ω] using hLs ω)
  have hSU : {s : ℝ | 0 ≤ s ∧ reserve M x π s.toNNReal ω = a} =
      {s : ℝ | 0 ≤ s ∧ y ω s - U ω s + L ω s = a} := by
    ext s; constructor <;> rintro ⟨hs,h⟩
    · exact ⟨hs,(hBal s hs).symm.trans h⟩
    · exact ⟨hs,(hBal s hs).trans h⟩
  have hSL : {s : ℝ | 0 ≤ s ∧ reserve M x π s.toNNReal ω = 0} =
      {s : ℝ | 0 ≤ s ∧ y ω s - U ω s + L ω s = 0} := by
    ext s; constructor <;> rintro ⟨hs,h⟩
    · exact ⟨hs,(hBal s hs).symm.trans h⟩
    · exact ⟨hs,(hBal s hs).trans h⟩
  have hu : pathMeasure (fun t => π.L t ω) = (U ω).measure := hUμ.1
  have hl : pathMeasure (fun t => π.R t ω) = (L ω).measure := hLμ.1
  refine ⟨?_,?_,?_,?_⟩
  · intro t
    have e := hBal (t : ℝ) t.coe_nonneg
    rw [Real.toNNReal_coe] at e
    rw [e]; exact hB ω (t : ℝ)
  · rw [hu,hSU]; exact hd.1
  · rw [hl,hSL]; exact hd.2.1
  · rw [hu,hl]; exact hd.2.2

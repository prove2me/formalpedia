-- Prove2me | solution 1 for Noba2021.Bridges.weakReflectedExitIdentity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:04:04.763996+00:00
-- url     : https://prove2.me/submissions/bda0eb86-fb8e-4f81-b13a-58936cf0a945

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a4.hex_38.Thm_Noba2021_Bridges_positiveShrinkingThresholdSequence
import Theorems.hex_f1.hex_a3.Thm_Noba2021_Bridges_upperReflectedDiscountOrder
import Theorems.hex_24.hex_99.Thm_Noba2021_Bridges_upperReflectedLowerLevelShift
import Theorems.hex_e2.hex_c0.Thm_Noba2021_Bridges_upperReflectedExitTransform
import Theorems.hex_81.hex_c7.Thm_Noba2021_Bridges_liftedLowerBoundaryExitSandwich
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    ∃ S W : ℝ → ℝ, Antitone S ∧ Antitone W ∧
      (∀ x, S x ∈ Icc 0 1 ∧ W x ∈ Icc 0 1) ∧ S a = nu M q a ∧
      (∀ c, (∀ b ∈ Ioo 0 a, c ≤ nu M q b) → c ≤ W a) ∧
      (∀ x ∈ Ioo 0 a, ContinuousWithinAt (phiUp M q a) (Icc 0 a) x →
        ContinuousWithinAt (phiDown M q a) (Icc 0 a) x →
        S x = phiDown M q a x + phiUp M q a x * S a ∧
        W x = phiDown M q a x + phiUp M q a x * W a) := by
  let R (l x : ℝ) := ∫ ω, disc q (firstBelow (upper M a x) l ω) ∂P
  obtain ⟨l,hlM,hl,hT⟩ := Noba2021.Bridges.positiveShrinkingThresholdSequence a ha
  obtain ⟨hR,hxM,hlMon⟩ := Noba2021.Bridges.upperReflectedDiscountOrder M q a hq
  let W (x : ℝ) := ⨅ n, R (l n) x
  have hb (x : ℝ) : BddBelow (range (fun n => R (l n) x)) :=
    ⟨0,fun _ ⟨n,he⟩ => he ▸ (hR (l n) x).1⟩
  have hW (x : ℝ) : Tendsto (fun n => R (l n) x) atTop (𝓝 (W x)) :=
    tendsto_atTop_ciInf ((hlMon x).comp_antitone hlM) (hb x)
  have hWM : Antitone W := by
    intro x y hxy
    exact le_of_tendsto_of_tendsto (hW y) (hW x) (Eventually.of_forall (fun n => hxM (l n) hxy))
  have hWa (n : ℕ) : R (l n) a = nu M q (a-l n) := by
    unfold R nu
    rw [Noba2021.Bridges.upperReflectedLowerLevelShift]
  refine ⟨R 0,W,hxM 0,hWM,?_,rfl,?_,?_⟩
  · intro x
    exact ⟨hR 0 x,⟨le_of_tendsto_of_tendsto tendsto_const_nhds (hW x)
      (Eventually.of_forall (fun n => (hR (l n) x).1)),
      le_of_tendsto_of_tendsto (hW x) tendsto_const_nhds
        (Eventually.of_forall (fun n => (hR (l n) x).2))⟩⟩
  · intro c hc
    exact le_of_tendsto_of_tendsto tendsto_const_nhds (hW a) (Eventually.of_forall (fun n => by
      change c ≤ R (l n) a
      rw [hWa]
      exact hc _ ⟨sub_pos.mpr (hl n).2,sub_lt_self _ (hl n).1⟩))
  · intro x hx hU hD
    refine ⟨Noba2021.Bridges.upperReflectedExitTransform M q a x hq ha ⟨hx.1.le,hx.2.le⟩,?_⟩
    have Hx : Tendsto (fun n => x-l n) atTop (𝓝 x) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub hT
    have hni : ∀ᶠ n in atTop, l n < x := hT.eventually (Iio_mem_nhds hx.1)
    have Hxs : Tendsto (fun n => x-l n) atTop (𝓝[Icc 0 a] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨Hx,hni.mono (fun n hn =>
        ⟨sub_nonneg.mpr (mem_Iio.mp hn).le,(sub_le_self _ (hl n).1.le).trans hx.2.le⟩)⟩
    have hs := fun n => Noba2021.Bridges.liftedLowerBoundaryExitSandwich M q a x (l n) hq.le (hl n).1.le
    have hU' : Tendsto (fun n => phiUp M q (a-l n) (x-l n)) atTop (𝓝 (phiUp M q a x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le (hU.tendsto.comp Hxs) tendsto_const_nhds
        (fun n => (hs n).1.1) (fun n => (hs n).1.2)
    have hD' : Tendsto (fun n => phiDown M q (a-l n) (x-l n)) atTop (𝓝 (phiDown M q a x)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hD.tendsto.comp Hxs)
        (fun n => (hs n).2.1) (fun n => (hs n).2.2)
    have heq : (fun n => R (l n) x) =ᶠ[atTop]
        (fun n => phiDown M q (a-l n) (x-l n) + phiUp M q (a-l n) (x-l n)*R (l n) a) := by
      filter_upwards [hni] with n hn
      rw [hWa]
      unfold R
      rw [Noba2021.Bridges.upperReflectedLowerLevelShift]
      exact Noba2021.Bridges.upperReflectedExitTransform M q _ _ hq
        (sub_pos.mpr (hl n).2) ⟨sub_nonneg.mpr (mem_Iio.mp hn).le,sub_le_sub_right hx.2.le _⟩
    exact tendsto_nhds_unique ((hW x).congr' heq) (hD'.add (hU'.mul (hW a)))

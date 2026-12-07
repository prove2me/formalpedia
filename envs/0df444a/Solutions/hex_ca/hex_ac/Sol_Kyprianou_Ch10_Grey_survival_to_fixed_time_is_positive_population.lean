-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.survival_to_fixed_time_is_positive_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:59:39.386627+00:00
-- url     : https://prove2.me/submissions/716a343e-73ef-47b6-b7bc-787c33c00fc9

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_23.hex_ad.Thm_Kyprianou_Ch10_Grey_no_zero_revival_at_fixed_time
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction)

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (x t : Time) (ht : 0 < t) :
    ∀ᵐ w ∂Y.law x, ((t : Mass) < extinction Y w ↔ Y.process t w ≠ 0) := by
  let δ (k : ℕ) : Time := 1 / ((k : Time) + 1)
  let E (k : ℕ) := {w | (∀ r : Time, Tendsto (fun q : Time => Y.process q w)
    (nhdsWithin r (Ici r)) (nhds (Y.process r w))) ∧
    (∃ r : Time, r < t ∧ Y.process r w = 0) ∧ (δ k : Mass) ≤ Y.process t w}
  have hδ (k : ℕ) : 0 < δ k := by dsimp [δ]; positivity
  have hnull (k : ℕ) : Y.law x (E k) = 0 :=
    Kyprianou.Ch10.Grey.no_zero_revival_at_fixed_time Y T hM hY x t (δ k) (hδ k)
  have hAE : ∀ᵐ w ∂Y.law x, w ∉ ⋃ k, E k := by
    rw [ae_iff]
    rw [show {a | ¬ a ∉ ⋃ k, E k} = ⋃ k, E k from by ext a; simp]
    exact measure_iUnion_null_iff.mpr hnull
  filter_upwards [hCd x,hAE] with w hC hEvent
  let S := {r : Mass | r ≠ ⊤ ∧ 0 < r ∧ Y.process r.toNNReal w = 0}
  constructor
  · intro h hx
    have hm : (t : Mass) ∈ S := ⟨ENNReal.coe_ne_top,ENNReal.coe_pos.mpr ht,by simpa using hx⟩
    exact h.not_ge (sInf_le hm)
  · intro hz
    by_contra! H
    change sInf S ≤ (t : Mass) at H
    rcases lt_or_eq_of_le H with hs | hs
    · obtain ⟨r,hr,hrt⟩ := sInf_lt_iff.mp hs
      have hp : 0 < Y.process t w := pos_iff_ne_zero.mpr hz
      have hrt' : r.toNNReal < t := by
        rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hr.1]
        exact hrt
      have hk : ∃ k : ℕ, (δ k : Mass) ≤ Y.process t w := by
        by_cases hx : Y.process t w = ⊤
        · exact ⟨0, by simp [hx]⟩
        obtain ⟨k,hk⟩ := exists_nat_one_div_lt (ENNReal.toReal_pos hp.ne' hx)
        refine ⟨k,?_⟩
        rw [← ENNReal.coe_toNNReal hx, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
        simpa only [δ,NNReal.coe_div,NNReal.coe_one,NNReal.coe_add,NNReal.coe_natCast,
          ENNReal.coe_toNNReal_eq_toReal] using hk.le
      obtain ⟨k,hk⟩ := hk
      exact hEvent (mem_iUnion.mpr ⟨k,hC.1,⟨r.toNNReal,hrt',hr.2.2⟩,hk⟩)
    · have hOpen : {m : Mass | m ≠ 0} ∈ nhds (Y.process t w) :=
        (isClosed_singleton (x := (0 : Mass))).isOpen_compl.mem_nhds hz
      have h : ∀ᶠ r in nhdsWithin t (Ici t), Y.process r w ≠ 0 := (hC.1 t).eventually hOpen
      obtain ⟨d,hd,hball⟩ := Metric.mem_nhdsWithin_iff.mp h
      let b : Time := Real.toNNReal ((t : ℝ) + d)
      have hB : (b : ℝ) = (t : ℝ) + d := Real.coe_toNNReal _ (by positivity)
      have htb : t < b := by rw [← NNReal.coe_lt_coe,hB]; linarith
      obtain ⟨r,hr,hrb⟩ := sInf_lt_iff.mp (show sInf S < (b : Mass) by
        rw [hs,ENNReal.coe_lt_coe]; exact htb)
      have htr : t ≤ r.toNNReal := by
        rw [← ENNReal.coe_le_coe,ENNReal.coe_toNNReal hr.1,← hs]
        exact sInf_le hr
      have hrb' : r.toNNReal < b := by
        rw [← ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hr.1]
        exact hrb
      have hdist : r.toNNReal ∈ Metric.ball t d := by
        rw [Metric.mem_ball,NNReal.dist_eq,abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr htr))]
        have H := NNReal.coe_lt_coe.mpr hrb'
        rw [hB] at H
        linarith
      exact hball ⟨hdist,htr⟩ hr.2.2

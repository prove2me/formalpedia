-- Prove2me | solution 1 for Kyprianou.Ch09.AppellLane.weakPassageIffRunningMaximum
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:35:55.745653+00:00
-- url     : https://prove2.me/submissions/2450312f-9c6c-489a-85db-3c473353ebf2

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.MonotoneConvergence
import Definitions.hex_7a.hex_3f.Def_Kyprianou_Ch09_SourceCore
import Theorems.hex_72.hex_40.Thm_Kyprianou_Ch03_quasiLeftContinuousAlongStoppingTimes
import Theorems.hex_3c.hex_20.Thm_Kyprianou_Ch09_stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
import Theorems.hex_9f.hex_1d.Thm_Kyprianou_Ch09_AppellLane_finiteWeakContact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : Kyprianou.Ch09.B1.SourceModel P X F)
    (hStop : ∀ a : ℝ, Kyprianou.Ch09.B1.AdmissibleStop F
      (Kyprianou.Ch09.B1.firstWeakAbove X a))
    (a : ℝ)
    (hBdd : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      BddAbove ((fun s => X s w) '' Set.Iic t)) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      a ≤ Kyprianou.Ch09.B1.pathSupAt X (t : WithTop ℝ≥0) w ↔
        Kyprianou.Ch09.B1.firstWeakAbove X a w ≤ (t : WithTop ℝ≥0) := by
  let levels (n : ℕ) : ℝ := a - 1 / ((n : ℝ) + 1)
  let τn (n : ℕ) := Kyprianou.Ch09.B1.firstWeakAbove X (levels n)
  let τ (w : Ω) := ⨆ n, τn n w
  let fin (t : WithTop ℝ≥0) := t.untopD 0
  have hfin (t : WithTop ℝ≥0) (ht : t ≠ ⊤) : t = (fin t : WithTop ℝ≥0) := by
    rcases t with _ | s
    · exact (ht rfl).elim
    · rfl
  have hmono (w : Ω) : Monotone (fun n => τn n w) := by
    intro n m hnm
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le hn (by gcongr)
    apply sInf_le_sInf
    rintro u ⟨v, hv, rfl⟩
    exact ⟨v, (sub_le_sub_left hdiv a).trans hv, rfl⟩
  have hStopn (n : ℕ) : IsStoppingTime F (τn n) := hStop (levels n)
  have hStopτ : IsStoppingTime F τ := by
    intro t
    have heq : {w : Ω | τ w ≤ (t : WithTop ℝ≥0)} =
        ⋂ n : ℕ, {w : Ω | τn n w ≤ (t : WithTop ℝ≥0)} := by
      ext w
      rw [mem_iInter]
      change (⨆ n, τn n w) ≤ (t : WithTop ℝ≥0) ↔ ∀ i, τn i w ≤ (t : WithTop ℝ≥0)
      exact iSup_le_iff
    rw [heq]
    exact MeasurableSet.iInter fun n => hStopn n t
  have hlevelsLt (n : ℕ) : levels n < a := sub_lt_self _ (one_div_pos.mpr (by positivity))
  have hlevelsLim : Tendsto levels atTop (𝓝 a) := by
    simpa only [levels, sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlevy := Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_kappaExistence_bernsteinOfReciprocal_levyBridge
    P X hX.1
  have hqlc := (Kyprianou.Ch03.quasiLeftContinuousAlongStoppingTimes P F X hlevy hX.2.1 τ τn
    (fun w => fin (τ w)) (fun n w => fin (τn n w))
    (fun w hw => hfin (τ w) (by simpa using hw))
    (fun n w hw => hfin (τn n w) (by simpa using hw))
    hStopτ hStopn (Eventually.of_forall hmono)
    (Eventually.of_forall fun w => tendsto_atTop_iSup (hmono w))).1
  filter_upwards [hqlc, hX.1.cadlag_ae, hBdd] with w hw hrc hbdd
  intro t
  have heq : Kyprianou.Ch09.B1.pathSupAt X (t : WithTop ℝ≥0) w =
      sSup ((fun s => X s w) '' Set.Iic t) := by
    unfold Kyprianou.Ch09.B1.pathSupAt
    have he : {s : ℝ≥0 | (s : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} = Iic t :=
      Set.ext (fun _ => WithTop.coe_le_coe)
    rw [he]
  rw [heq]
  constructor
  · intro h
    have hb (n : ℕ) : τn n w ≤ (t : WithTop ℝ≥0) := by
      obtain ⟨b, hb, hab⟩ := exists_lt_of_lt_csSup
        (show ((fun s => X s w) '' Set.Iic t).Nonempty from ⟨X t w, t, self_mem_Iic, rfl⟩)
        ((hlevelsLt n).trans_le h)
      obtain ⟨s, hs, rfl⟩ := hb
      have h := show τn n w ≤ (s : WithTop ℝ≥0) from sInf_le ⟨s, hab.le, rfl⟩
      exact h.trans (WithTop.coe_le_coe.mpr hs)
    have hbτ : τ w ≤ (t : WithTop ℝ≥0) := iSup_le hb
    have hnot : τ w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hbτ
    have hcontact : a ≤ X (fin (τ w)) w := by
      refine le_of_tendsto_of_tendsto' hlevelsLim (hw (by simpa using hnot)) fun n => ?_
      have hnnot : τn n w ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top (hb n)
      exact Kyprianou.Ch09.AppellLane.finiteWeakContact
        (fun s => X s w) (levels n) (fin (τn n w)) (hrc _).1 (hfin _ hnnot)
    have halt : Kyprianou.Ch09.B1.firstWeakAbove X a w ≤ τ w := by
      rw [hfin _ hnot]
      exact sInf_le ⟨fin (τ w), hcontact, rfl⟩
    exact halt.trans hbτ
  · intro h
    have hnot : Kyprianou.Ch09.B1.firstWeakAbove X a w ≠ ⊤ :=
      ne_top_of_le_ne_top WithTop.coe_ne_top h
    let s := fin (Kyprianou.Ch09.B1.firstWeakAbove X a w)
    have hs : Kyprianou.Ch09.B1.firstWeakAbove X a w = (s : WithTop ℝ≥0) := hfin _ hnot
    have hcontact := Kyprianou.Ch09.AppellLane.finiteWeakContact
      (fun u => X u w) a s (hrc _).1 hs
    have hst : s ≤ t := WithTop.coe_le_coe.mp (by rwa [← hs])
    exact hcontact.trans (le_csSup (hbdd t) ⟨s, hst, rfl⟩)

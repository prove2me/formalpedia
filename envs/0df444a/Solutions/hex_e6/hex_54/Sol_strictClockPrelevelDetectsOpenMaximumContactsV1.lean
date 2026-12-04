-- Prove2me | solution 1 for strictClockPrelevelDetectsOpenMaximumContactsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T23:48:36.20786+00:00
-- url     : https://prove2.me/submissions/45757a1c-b3dd-4362-967d-cf1e3009a029

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Instances.NNReal.Lemmas
open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (w : Ω) (t : NNReal) (ht : 0 < t) (hm : Monotone (fun u => L u w))
    (hSupport : HasLocalTimeSupportAtMaximum X L w) :
    let s := sSup ((fun u => L u w) '' Iio t)
    s ≤ L t w ∧ (∀ a < t,
      L a w < s ↔ ∃ c : NNReal, a < c ∧ c < t ∧ X c w = runningMaximum X c w) := by
  let E : Set NNReal := (fun u => L u w) '' Iio t
  let s := sSup E
  have hN : E.Nonempty := ⟨L 0 w,0,ht,rfl⟩
  have hB : BddAbove E := ⟨L t w,by rintro _ ⟨u,hu,rfl⟩; exact hm (le_of_lt hu)⟩
  refine ⟨csSup_le hN (by rintro _ ⟨u,hu,rfl⟩; exact hm (le_of_lt hu)),?_⟩
  obtain ⟨f,hf,hSupp⟩ := hSupport
  let mu := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac 0
  change mu.support = _ at hSupp
  have hI (a u : NNReal) : 0 < mu (Ioc a u) ↔ L a w < L u w := by
    have hD : Measure.dirac (0 : NNReal) (Ioc a u) = 0 := by
      rw [Measure.dirac_apply' _ measurableSet_Ioc]
      simp [not_lt_of_ge (show (0:NNReal) ≤ a from bot_le)]
    dsimp only [mu]
    rw [Measure.add_apply,Measure.smul_apply,hD,smul_zero,add_zero,
      f.measure_Ioc,ENNReal.ofReal_pos,sub_pos,hf,hf,NNReal.coe_lt_coe] <;> exact measurableSet_Ioc
  intro a ha
  change L a w < s ↔ _
  constructor
  · intro h
    obtain ⟨_,⟨u,hu,rfl⟩,hLu⟩ := exists_lt_of_lt_csSup hN h
    have hP := (hI a u).2 hLu
    have hC : ∃ c ∈ Ioc a u, c ∈ mu.support := by
      by_contra! no
      have sub : Ioc a u ⊆ mu.supportᶜ := fun c hc => no c hc
      have hle := measure_mono (μ := mu) sub
      rw [Measure.measure_compl_support] at hle
      exact hP.not_ge hle
    obtain ⟨c,hcI,hc⟩ := hC
    rw [hSupp] at hc
    have hcO : Ioo a t ∈ 𝓝 c := Ioo_mem_nhds hcI.1 (hcI.2.trans_lt hu)
    obtain ⟨v,hv,hvC⟩ := mem_closure_iff_nhds.mp hc (Ioo a t) hcO
    exact ⟨v,hv.1,hv.2,hvC⟩
  · rintro ⟨c,hac,hct,hc⟩
    obtain ⟨u,hcu,hut⟩ := exists_between hct
    have hc' : c ∈ mu.support := hSupp.symm ▸ subset_closure hc
    have hP : 0 < mu (Ioc a u) := (Measure.mem_support_iff_forall c).mp hc' _ (Ioc_mem_nhds hac hcu)
    exact ((hI a u).1 hP).trans_le (le_csSup hB ⟨u,hut,rfl⟩)

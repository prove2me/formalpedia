-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedClockStieltjesSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:19:57.805608+00:00
-- url     : https://prove2.me/submissions/570f320f-a8f1-439e-8d55-42dd1fe506f9

import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Data.Set.Card
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (C : Set NNReal) (hfin : ∀ t : NNReal, (C ∩ Ioc 0 t).Finite)
    (M : Nat → NNReal) (hM : ∀ i, 0 < M i)
    (L : NNReal → NNReal)
    (hL : ∀ t, L t = ∑ i ∈ Finset.range ((C ∩ Ioc 0 t).ncard + 1), M i)
    (hm : Monotone L)
    (hr : ∀ t, ContinuousWithinAt L (Ici t) t) :
    ∃ f : StieltjesFunction NNReal, (∀ t, f t = (L t : Real)) ∧
      (f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac 0).support =
        closure (insert 0 (C ∩ Ioi 0)) := by
  classical
  let f : StieltjesFunction NNReal :=
    ⟨fun t => (L t : Real),fun a b hab => by exact_mod_cast hm hab,
      fun t => NNReal.continuous_coe.continuousAt.comp_continuousWithinAt (hr t)⟩
  let μ := f.measure + ENNReal.ofReal (L 0 : Real) • Measure.dirac (0 : NNReal)
  refine ⟨f,fun _ => rfl,?_⟩
  change μ.support = _
  have hzero : L 0 = M 0 := by rw [hL]; simp
  have hI (a b : NNReal) (hab : a ≤ b) :
      0 < μ (Ioc a b) ↔ (C ∩ Ioc a b).Nonempty := by
    have hdirac : Measure.dirac (0 : NNReal) (Ioc a b) = 0 := by
      rw [Measure.dirac_apply]
      simp
    have hμ : μ (Ioc a b) = ENNReal.ofReal ((L b : Real) - (L a : Real)) := by
      dsimp [μ]
      rw [hdirac,mul_zero,add_zero,
        StieltjesFunction.measure_Ioc]
    rw [hμ, ENNReal.ofReal_pos,sub_pos]
    let A := C ∩ Ioc 0 a
    let B := C ∩ Ioc 0 b
    have hAB : A ⊆ B := fun x hx => ⟨hx.1,hx.2.1,hx.2.2.trans hab⟩
    constructor
    · intro h
      by_contra! hn
      have he : A = B := by
        apply subset_antisymm hAB
        intro x hx
        refine ⟨hx.1,hx.2.1,?_⟩
        by_contra! hxa
        have hx' : x ∈ C ∩ Ioc a b := ⟨hx.1,hxa,hx.2.2⟩
        rw [hn] at hx'
        exact hx'
      have he' : L a = L b := by
        rw [hL a,hL b]
        change (∑ i ∈ Finset.range (A.ncard+1), M i) =
          ∑ i ∈ Finset.range (B.ncard+1), M i
        rw [he]
      rw [he'] at h
      exact (lt_irrefl _) h
    · rintro ⟨x,hx⟩
      have hstrict : A ⊂ B := by
        refine ⟨hAB,?_⟩
        intro hBA
        have hmem := hBA ⟨hx.1,zero_le.trans_lt hx.2.1,hx.2.2⟩
        exact (not_le_of_gt hx.2.1) hmem.2.2
      have hc : A.ncard < B.ncard := Set.ncard_lt_ncard hstrict (hfin b)
      have hle : (∑ i ∈ Finset.range (A.ncard+2), M i) ≤
          ∑ i ∈ Finset.range (B.ncard+1), M i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.range_subset_range.mpr (by omega)
        · intro i _ _
          exact zero_le
      have hlt : (∑ i ∈ Finset.range (A.ncard+1), M i) <
          ∑ i ∈ Finset.range (A.ncard+2), M i := by
        calc
          _ < (∑ i ∈ Finset.range (A.ncard+1), M i) + M (A.ncard+1) :=
            lt_add_of_pos_right _ (hM _)
          _ = _ := (Finset.sum_range_succ _ _).symm
      exact_mod_cast (show L a < L b from by
        rw [hL a,hL b]
        exact hlt.trans_le hle)
  apply subset_antisymm
  · intro t ht
    by_contra hn
    have ht0 : t ≠ 0 := fun he => hn (he ▸ subset_closure (mem_insert _ _))
    let U := (closure (insert 0 (C ∩ Ioi 0)))ᶜ
    have hU : U ∈ nhds t := isClosed_closure.isOpen_compl.mem_nhds hn
    obtain ⟨a,b,hab,hsub⟩ :=
      (mem_nhds_iff_exists_Ioo_subset' ⟨0,bot_lt_iff_ne_bot.mpr ht0⟩
        ⟨t+1,by simp⟩).mp hU
    obtain ⟨v,htv,hvb⟩ := exists_between hab.2
    have hnull : μ (Ioc a v) = 0 := by
      apply le_antisymm _ bot_le
      by_contra! hp
      obtain ⟨x,hx⟩ := (hI a v (hab.1.le.trans htv.le)).mp hp
      have hxU := hsub ⟨hx.2.1,hx.2.2.trans_lt hvb⟩
      exact hxU (subset_closure (mem_insert_of_mem _ ⟨hx.1,zero_le.trans_lt hx.2.1⟩))
    have hnhds : Ioc a v ∈ nhds t :=
      Filter.mem_of_superset (Ioo_mem_nhds hab.1 htv) Ioo_subset_Ioc_self
    exact (ne_of_gt ((Measure.mem_support_iff_forall t).mp ht _ hnhds)) hnull
  · apply closure_minimal _ μ.isClosed_support
    intro t ht
    rcases (mem_insert_iff.mp ht) with h | h
    · subst t
      apply (Measure.mem_support_iff_forall 0).mpr
      intro U hU
      have hU0 : (0 : NNReal) ∈ U := mem_of_mem_nhds hU
      have hsingle : 0 < μ {0} := by
        dsimp [μ]
        rw [Measure.dirac_apply_of_mem (mem_singleton _)]
        simp only [smul_eq_mul,mul_one]
        exact (ENNReal.ofReal_pos.mpr (NNReal.coe_pos.mpr (show 0 < L 0 from by rw [hzero]; exact hM 0))).trans_le (by simp)
      exact hsingle.trans_le (measure_mono (singleton_subset_iff.mpr hU0))
    · apply (Measure.mem_support_iff_forall t).mpr
      intro U hU
      obtain ⟨a,hat,hsub⟩ := exists_Ioc_subset_of_mem_nhds hU ⟨0,h.2⟩
      exact ((hI a t hat.le).mpr ⟨t,h.1,hat,le_rfl⟩).trans_le (measure_mono hsub)

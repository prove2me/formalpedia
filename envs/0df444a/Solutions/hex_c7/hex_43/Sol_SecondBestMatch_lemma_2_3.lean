-- Prove2me | solution 1 for SecondBestMatch.lemma_2_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:29:32.274057+00:00
-- url     : https://prove2.me/submissions/f3d4ccc1-6a13-4a28-b68f-263200aeb088

import Mathlib
import Definitions.hex_67.hex_7c.Def_MatchingGFT_TightE_Market
import Definitions.hex_1c.hex_7d.Def_SecondBestMatch_IsUnitMarket
import Definitions.hex_d6.hex_e3.Def_SecondBestMatch_IsAdmissible
import Definitions.hex_ee.hex_5e.Def_SecondBestMatch_IsBIC
import Definitions.hex_1b.hex_9d.Def_SecondBestMatch_IsInterimIR
import Definitions.hex_37.hex_b1.Def_SecondBestMatch_IsExAnteWBB
import Definitions.hex_11.hex_09.Def_SecondBestMatch_IsStrongBB

open MeasureTheory Set Filter Topology MatchingGFT.TightE

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace SecondBestMatch.L23Aux

variable {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]

theorem mp_upd {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] (i : ι) :
    MeasurePreserving (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  refine ⟨measurable_update', ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply measurable_update' (MeasurableSet.univ_pi hs)]
  have : (fun p : (ι → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun k => ?_, by simpa using h i⟩
      by_cases hk : k = i
      · subst hk; simp
      · simpa [Function.update_of_ne hk] using h k
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simpa using h2
      · simpa [Function.update_of_ne hk] using h1 k
  rw [this, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun k => μ k (s k)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem probs (m : Market B S) (hm : m.IsValid) :
    (∀ i, IsProbabilityMeasure (m.buyerLaw i)) ∧ (∀ j, IsProbabilityMeasure (m.sellerLaw j)) :=
  ⟨fun i => (hm.buyerLaw_valid i).1, fun j => (hm.sellerLaw_valid j).1⟩

theorem isProb (m : Market B S) (hm : m.IsValid) : IsProbabilityMeasure (typeMeasure m) := by
  haveI := (probs m hm).1; haveI := (probs m hm).2
  unfold typeMeasure buyerMeasure sellerMeasure; infer_instance

theorem mpB (m : Market B S) (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun p : Profile B S × ℝ => updateBuyer p.1 i p.2)
      ((typeMeasure m).prod (m.buyerLaw i)) (typeMeasure m) := by
  haveI := (probs m hm).1; haveI := (probs m hm).2
  unfold typeMeasure buyerMeasure sellerMeasure
  set PF := Measure.pi m.buyerLaw
  set PG := Measure.pi m.sellerLaw
  set Fi := m.buyerLaw i
  have e1 := measurePreserving_prodAssoc PF PG Fi
  have e2 := (MeasurePreserving.id PF).prod (Measure.measurePreserving_swap (μ := PG) (ν := Fi))
  have e3 := (measurePreserving_prodAssoc PF Fi PG).symm MeasurableEquiv.prodAssoc
  have e4 := (mp_upd m.buyerLaw i).prod (MeasurePreserving.id PG)
  have := e4.comp (e3.comp (e2.comp e1))
  convert this using 1
  funext ⟨⟨v, c⟩, x⟩; rfl

theorem mpS (m : Market B S) (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun p : Profile B S × ℝ => updateSeller p.1 j p.2)
      ((typeMeasure m).prod (m.sellerLaw j)) (typeMeasure m) := by
  haveI := (probs m hm).1; haveI := (probs m hm).2
  unfold typeMeasure buyerMeasure sellerMeasure
  set PF := Measure.pi m.buyerLaw
  set PG := Measure.pi m.sellerLaw
  set Gj := m.sellerLaw j
  have e1 := measurePreserving_prodAssoc PF PG Gj
  have e4 := (MeasurePreserving.id PF).prod (mp_upd m.sellerLaw j)
  have := e4.comp e1
  convert this using 1
  funext ⟨⟨v, c⟩, x⟩; rfl

theorem mp_buyer (m : Market B S) (hm : m.IsValid) (i : B) :
    MeasurePreserving (fun t : Profile B S => t.1 i) (typeMeasure m) (m.buyerLaw i) := by
  haveI := (probs m hm).1; haveI := (probs m hm).2
  haveI : IsProbabilityMeasure (sellerMeasure m) := by unfold sellerMeasure; infer_instance
  have h1 : MeasurePreserving Prod.fst ((buyerMeasure m).prod (sellerMeasure m)) (buyerMeasure m) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Function.eval i) (buyerMeasure m) (m.buyerLaw i) :=
    measurePreserving_eval _ i
  exact h2.comp h1

theorem mp_seller (m : Market B S) (hm : m.IsValid) (j : S) :
    MeasurePreserving (fun t : Profile B S => t.2 j) (typeMeasure m) (m.sellerLaw j) := by
  haveI := (probs m hm).1; haveI := (probs m hm).2
  haveI : IsProbabilityMeasure (buyerMeasure m) := by unfold buyerMeasure; infer_instance
  haveI : IsProbabilityMeasure (sellerMeasure m) := by unfold sellerMeasure; infer_instance
  have h1 : MeasurePreserving Prod.snd ((buyerMeasure m).prod (sellerMeasure m)) (sellerMeasure m) :=
    measurePreserving_snd
  have h2 : MeasurePreserving (Function.eval j) (sellerMeasure m) (m.sellerLaw j) :=
    measurePreserving_eval _ j
  exact h2.comp h1

/-- Averaging the interim function of an integrable `f` over the agent's own type recovers `∫ f`. -/
theorem avgB (m : Market B S) (hm : m.IsValid) (i : B) (f : Profile B S → ℝ)
    (hf : Integrable f (typeMeasure m)) :
    Integrable (fun t => ∫ s, f (updateBuyer s i (t.1 i)) ∂typeMeasure m) (typeMeasure m) ∧
      ∫ t, (∫ s, f (updateBuyer s i (t.1 i)) ∂typeMeasure m) ∂typeMeasure m =
        ∫ t, f t ∂typeMeasure m := by
  haveI := (probs m hm).1; haveI := isProb m hm
  have hΦ := mpB m hm i
  have hg : Integrable (fun p : Profile B S × ℝ => f (updateBuyer p.1 i p.2))
      ((typeMeasure m).prod (m.buyerLaw i)) := hΦ.integrable_comp_of_integrable hf
  have ha : Integrable (fun x => ∫ s, f (updateBuyer s i x) ∂typeMeasure m) (m.buyerLaw i) :=
    hg.integral_prod_right
  have hc := mp_buyer m hm i
  refine ⟨hc.integrable_comp_of_integrable ha, ?_⟩
  have h1 := integral_map (μ := typeMeasure m) hc.measurable.aemeasurable
    (f := fun x => ∫ s, f (updateBuyer s i x) ∂typeMeasure m)
    (by rw [hc.map_eq]; exact ha.aestronglyMeasurable)
  rw [hc.map_eq] at h1
  rw [← h1, ← integral_prod_symm _ hg]
  have h2 := integral_map (μ := (typeMeasure m).prod (m.buyerLaw i)) hΦ.measurable.aemeasurable
    (f := f) (by rw [hΦ.map_eq]; exact hf.aestronglyMeasurable)
  rw [hΦ.map_eq] at h2
  exact h2.symm

theorem avgS (m : Market B S) (hm : m.IsValid) (j : S) (f : Profile B S → ℝ)
    (hf : Integrable f (typeMeasure m)) :
    Integrable (fun t => ∫ s, f (updateSeller s j (t.2 j)) ∂typeMeasure m) (typeMeasure m) ∧
      ∫ t, (∫ s, f (updateSeller s j (t.2 j)) ∂typeMeasure m) ∂typeMeasure m =
        ∫ t, f t ∂typeMeasure m := by
  haveI := (probs m hm).2; haveI := isProb m hm
  have hΦ := mpS m hm j
  have hg : Integrable (fun p : Profile B S × ℝ => f (updateSeller p.1 j p.2))
      ((typeMeasure m).prod (m.sellerLaw j)) := hΦ.integrable_comp_of_integrable hf
  have ha : Integrable (fun x => ∫ s, f (updateSeller s j x) ∂typeMeasure m) (m.sellerLaw j) :=
    hg.integral_prod_right
  have hc := mp_seller m hm j
  refine ⟨hc.integrable_comp_of_integrable ha, ?_⟩
  have h1 := integral_map (μ := typeMeasure m) hc.measurable.aemeasurable
    (f := fun x => ∫ s, f (updateSeller s j x) ∂typeMeasure m)
    (by rw [hc.map_eq]; exact ha.aestronglyMeasurable)
  rw [hc.map_eq] at h1
  rw [← h1, ← integral_prod_symm _ hg]
  have h2 := integral_map (μ := (typeMeasure m).prod (m.sellerLaw j)) hΦ.measurable.aemeasurable
    (f := f) (by rw [hΦ.map_eq]; exact hf.aestronglyMeasurable)
  rw [hΦ.map_eq] at h2
  exact h2.symm


section Construction
variable (m : Market B S) (A : Mechanism B S) (i0 : B) (j0 : S)

noncomputable def muB (i : B) : ℝ := ∫ s, A.pay s i ∂typeMeasure m
noncomputable def muR (j : S) : ℝ := ∫ s, A.recv s j ∂typeMeasure m

noncomputable def recvN (t : Profile B S) (j : S) : ℝ :=
  interimRecv m A j (t.2 j) + if j = j0 then interimPay m A i0 (t.1 i0) - muB m A i0 else 0

noncomputable def Hf (t : Profile B S) : ℝ :=
  (∑ j, interimRecv m A j (t.2 j)) - ∑ i' ∈ Finset.univ.erase i0, interimPay m A i' (t.1 i')

noncomputable def payN (t : Profile B S) (i : B) : ℝ :=
  if i = i0 then (∑ j, recvN m A i0 j0 t j) - ∑ i' ∈ Finset.univ.erase i0, interimPay m A i' (t.1 i')
  else interimPay m A i (t.1 i)

theorem payN_i0 (t : Profile B S) :
    payN m A i0 j0 t i0 = Hf m A i0 t + (interimPay m A i0 (t.1 i0) - muB m A i0) := by
  simp only [payN, if_true, recvN, Hf, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
  ring

theorem Hf_updB (t : Profile B S) (z : ℝ) : Hf m A i0 (updateBuyer t i0 z) = Hf m A i0 t := by
  simp only [Hf, updateBuyer]
  congr 1
  refine Finset.sum_congr rfl fun i' hi' => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi')]

theorem payN_upd (t : Profile B S) (i : B) (z : ℝ) :
    payN m A i0 j0 (updateBuyer t i z) i =
      if i = i0 then Hf m A i0 t + (interimPay m A i0 z - muB m A i0) else interimPay m A i z := by
  split_ifs with h
  · subst h; rw [payN_i0, Hf_updB]; simp [updateBuyer]
  · simp [payN, h, updateBuyer]

theorem recvN_upd (t : Profile B S) (j : S) (z : ℝ) :
    recvN m A i0 j0 (updateSeller t j z) j =
      interimRecv m A j z + if j = j0 then interimPay m A i0 (t.1 i0) - muB m A i0 else 0 := by
  simp [recvN, updateSeller]

variable {m A}

theorem intB (hm : m.IsValid) (hA : IsAdmissible m A) (i : B) :
    Integrable (fun t => interimPay m A i (t.1 i)) (typeMeasure m) ∧
      ∫ t, interimPay m A i (t.1 i) ∂typeMeasure m = muB m A i :=
  avgB m hm i (fun t => A.pay t i) (hA.pay_integrable i)

theorem intS (hm : m.IsValid) (hA : IsAdmissible m A) (j : S) :
    Integrable (fun t => interimRecv m A j (t.2 j)) (typeMeasure m) ∧
      ∫ t, interimRecv m A j (t.2 j) ∂typeMeasure m = muR m A j :=
  avgS m hm j (fun t => A.recv t j) (hA.recv_integrable j)

theorem intH (hm : m.IsValid) (hA : IsAdmissible m A) :
    Integrable (Hf m A i0) (typeMeasure m) ∧
      ∫ t, Hf m A i0 t ∂typeMeasure m =
        (∑ j, muR m A j) - ∑ i' ∈ Finset.univ.erase i0, muB m A i' := by
  have h1 : Integrable (fun t => ∑ j, interimRecv m A j (t.2 j)) (typeMeasure m) :=
    integrable_finset_sum _ fun j _ => (intS hm hA j).1
  have h2 : Integrable (fun t => ∑ i' ∈ Finset.univ.erase i0, interimPay m A i' (t.1 i'))
      (typeMeasure m) := integrable_finset_sum _ fun i _ => (intB hm hA i).1
  refine ⟨h1.sub h2, ?_⟩
  unfold Hf
  rw [integral_sub h1 h2, integral_finsetSum _ fun j _ => (intS hm hA j).1,
    integral_finsetSum _ fun i _ => (intB hm hA i).1]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => (intS hm hA j).2
  · exact Finset.sum_congr rfl fun i _ => (intB hm hA i).2

end Construction


section NewMech
variable {m : Market B S} {A : Mechanism B S} (i0 : B) (j0 : S)

noncomputable def sig (m : Market B S) (A : Mechanism B S) : ℝ := (∑ i, muB m A i) - ∑ j, muR m A j

theorem newPay (hm : m.IsValid) (hA : IsAdmissible m A) (i : B) (z : ℝ) :
    Integrable (fun t => payN m A i0 j0 (updateBuyer t i z) i) (typeMeasure m) ∧
      ∫ t, payN m A i0 j0 (updateBuyer t i z) i ∂typeMeasure m =
        interimPay m A i z - if i = i0 then sig m A else 0 := by
  haveI := isProb m hm
  simp_rw [payN_upd]
  split_ifs with h
  · subst h
    have hH := intH i hm hA
    refine ⟨hH.1.add (integrable_const _), ?_⟩
    rw [integral_add hH.1 (integrable_const _), hH.2, integral_const]
    simp only [probReal_univ, one_smul, sig]
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    ring
  · refine ⟨integrable_const _, ?_⟩
    simp

theorem newRecv (hm : m.IsValid) (hA : IsAdmissible m A) (j : S) (z : ℝ) :
    Integrable (fun t => recvN m A i0 j0 (updateSeller t j z) j) (typeMeasure m) ∧
      ∫ t, recvN m A i0 j0 (updateSeller t j z) j ∂typeMeasure m = interimRecv m A j z := by
  haveI := isProb m hm
  simp_rw [recvN_upd]
  split_ifs with h
  · have hb := intB hm hA i0
    have hi : Integrable (fun t => interimPay m A i0 (t.1 i0) - muB m A i0) (typeMeasure m) :=
      hb.1.sub (integrable_const _)
    refine ⟨(integrable_const _).add hi, ?_⟩
    rw [integral_add (integrable_const _) hi, integral_sub hb.1 (integrable_const _), hb.2,
      integral_const, integral_const]
    simp
  · refine ⟨by simpa using integrable_const (interimRecv m A j z), ?_⟩
    simp

theorem payN_int (hm : m.IsValid) (hA : IsAdmissible m A) (i : B) :
    Integrable (fun t => payN m A i0 j0 t i) (typeMeasure m) := by
  haveI := isProb m hm
  by_cases h : i = i0
  · subst h
    simp_rw [payN_i0]
    exact (intH i hm hA).1.add ((intB hm hA i).1.sub (integrable_const _))
  · simp only [payN, h, if_false]; exact (intB hm hA i).1

theorem recvN_int (hm : m.IsValid) (hA : IsAdmissible m A) (j : S) :
    Integrable (fun t => recvN m A i0 j0 t j) (typeMeasure m) := by
  haveI := isProb m hm
  unfold recvN
  split_ifs with h
  · exact (intS hm hA j).1.add ((intB hm hA i0).1.sub (integrable_const _))
  · simpa using (intS hm hA j).1

theorem bb (t : Profile B S) :
    ∑ i, payN m A i0 j0 t i = ∑ j, recvN m A i0 j0 t j := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
  have : ∑ i ∈ Finset.univ.erase i0, payN m A i0 j0 t i =
      ∑ i ∈ Finset.univ.erase i0, interimPay m A i (t.1 i) :=
    Finset.sum_congr rfl fun i hi => by simp [payN, Finset.ne_of_mem_erase hi]
  rw [this]; simp only [payN, if_true]; ring

end NewMech


theorem ae_cube (m : Market B S) (hm : IsUnitMarket m) : ∀ᵐ t ∂typeMeasure m, InUnitCube t := by
  haveI := (probs m hm.1).1; haveI := (probs m hm.1).2
  have hb : ∀ i, ∀ᵐ t ∂typeMeasure m, t.1 i ∈ Icc (0 : ℝ) 1 := by
    intro i
    have : ∀ᵐ x ∂(m.buyerLaw i), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hm.2.1 i)
    exact (mp_buyer m hm.1 i).quasiMeasurePreserving.ae this
  have hs : ∀ j, ∀ᵐ t ∂typeMeasure m, t.2 j ∈ Icc (0 : ℝ) 1 := by
    intro j
    have : ∀ᵐ x ∂(m.sellerLaw j), x ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      exact (prob_compl_eq_zero_iff measurableSet_Icc).2 (hm.2.2 j)
    exact (mp_seller m hm.1 j).quasiMeasurePreserving.ae this
  have h1 := ae_all_iff.2 hb
  have h2 := ae_all_iff.2 hs
  filter_upwards [h1, h2] with t ht1 ht2
  exact ⟨ht1, ht2⟩

theorem main (m : Market B S) (hm : IsUnitMarket m)
    (q : Profile B S → Finset (B × S) → ℝ) :
    (∃ (p : Profile B S → B → ℝ) (r : Profile B S → S → ℝ),
      IsAdmissible m ⟨q, p, r⟩ ∧ IsBIC m ⟨q, p, r⟩ ∧ IsInterimIR m ⟨q, p, r⟩ ∧
        IsExAnteWBB m ⟨q, p, r⟩) ↔
    (∃ (p' : Profile B S → B → ℝ) (r' : Profile B S → S → ℝ),
      IsAdmissible m ⟨q, p', r'⟩ ∧ IsBIC m ⟨q, p', r'⟩ ∧ IsInterimIR m ⟨q, p', r'⟩ ∧
        IsStrongBB (⟨q, p', r'⟩ : Mechanism B S)) := by
  constructor
  · rintro ⟨p, r, hA, hBIC, hIR, hW⟩
    by_cases hne : Nonempty B ∧ Nonempty S
    · obtain ⟨⟨i0⟩, ⟨j0⟩⟩ := hne
      set A : Mechanism B S := ⟨q, p, r⟩ with hAdef
      have hp : ∀ i z, interimPay m ⟨q, payN m A i0 j0, recvN m A i0 j0⟩ i z =
          interimPay m A i z - if i = i0 then sig m A else 0 :=
        fun i z => (newPay i0 j0 hm.1 hA i z).2
      have hr : ∀ j z, interimRecv m ⟨q, payN m A i0 j0, recvN m A i0 j0⟩ j z =
          interimRecv m A j z :=
        fun j z => (newRecv i0 j0 hm.1 hA j z).2
      have hsig : 0 ≤ sig m A := by
        unfold IsExAnteWBB at hW; unfold sig muB muR; linarith [hW]
      refine ⟨payN m A i0 j0, recvN m A i0 j0, ?_, ?_, ?_, ?_⟩
      · exact
          { alloc_measurable := hA.alloc_measurable
            alloc_nonneg := hA.alloc_nonneg
            alloc_feasible := hA.alloc_feasible
            alloc_sum := hA.alloc_sum
            pay_integrable := fun i => payN_int i0 j0 hm.1 hA i
            pay_interim_integrable := fun i z _ => (newPay i0 j0 hm.1 hA i z).1
            recv_integrable := fun j => recvN_int i0 j0 hm.1 hA j
            recv_interim_integrable := fun j z _ => (newRecv i0 j0 hm.1 hA j z).1 }
      · refine ⟨fun i v hv z hz => ?_, fun j c hc w hw => ?_⟩
        · rw [hp, hp]; have := hBIC.1 i v hv z hz; split_ifs <;> linarith
        · rw [hr, hr]; exact hBIC.2 j c hc w hw
      · refine ⟨fun i v hv => ?_, fun j c hc => ?_⟩
        · rw [hp]; have := hIR.1 i v hv; split_ifs <;> linarith
        · rw [hr]; exact hIR.2 j c hc
      · intro t _; exact bb i0 j0 t
    · have hE : m.edges = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e _ => hne ⟨⟨e.1⟩, ⟨e.2⟩⟩
      refine ⟨fun _ _ => 0, fun _ _ => 0, ?_, ?_, ?_, ?_⟩
      · exact
          { alloc_measurable := hA.alloc_measurable
            alloc_nonneg := hA.alloc_nonneg
            alloc_feasible := hA.alloc_feasible
            alloc_sum := hA.alloc_sum
            pay_integrable := fun i => integrable_zero _ _ _
            pay_interim_integrable := fun i z _ => integrable_zero _ _ _
            recv_integrable := fun j => integrable_zero _ _ _
            recv_interim_integrable := fun j z _ => integrable_zero _ _ _ }
      · refine ⟨fun i v hv z hz => ?_, fun j c hc w hw => ?_⟩ <;>
          simp [interimBuyerService, interimSellerService, buyerService, sellerService,
            interimPay, interimRecv, hE]
      · refine ⟨fun i v hv => ?_, fun j c hc => ?_⟩ <;>
          simp [interimBuyerService, interimSellerService, buyerService, sellerService,
            interimPay, interimRecv, hE]
      · intro t _; simp
  · rintro ⟨p', r', hA, hBIC, hIR, hBB⟩
    refine ⟨p', r', hA, hBIC, hIR, ?_⟩
    unfold IsExAnteWBB
    rw [← integral_finsetSum _ fun j _ => hA.recv_integrable j,
      ← integral_finsetSum _ fun i _ => hA.pay_integrable i]
    refine le_of_eq (integral_congr_ae ?_)
    filter_upwards [ae_cube m hm] with t ht
    exact (hBB t ht).symm

end SecondBestMatch.L23Aux

open SecondBestMatch in
theorem solution {B S : Type*} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] (m : Market B S) (hm : IsUnitMarket m)
    (q : Profile B S → Finset (B × S) → ℝ) :
    (∃ (p : Profile B S → B → ℝ) (r : Profile B S → S → ℝ),
      IsAdmissible m ⟨q, p, r⟩ ∧ IsBIC m ⟨q, p, r⟩ ∧ IsInterimIR m ⟨q, p, r⟩ ∧
        IsExAnteWBB m ⟨q, p, r⟩) ↔
    (∃ (p' : Profile B S → B → ℝ) (r' : Profile B S → S → ℝ),
      IsAdmissible m ⟨q, p', r'⟩ ∧ IsBIC m ⟨q, p', r'⟩ ∧ IsInterimIR m ⟨q, p', r'⟩ ∧
        IsStrongBB (⟨q, p', r'⟩ : Mechanism B S)) :=
  SecondBestMatch.L23Aux.main m hm q

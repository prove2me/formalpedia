-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_14_coupling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:41:30.904813+00:00
-- url     : https://prove2.me/submissions/dbaf26a3-8463-43ad-b154-7b0f117079f2

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace RevAux

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]



section single
variable {μS : Measure ℝ} [IsProbabilityMeasure μS] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

lemma good_single (hS : IsTimeLaw μS) (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o))
    (hind : iIndepFun Y P) (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS) :
    ∀ᵐ ω ∂P, 0 < Y none ω ∧ (∀ j, 0 ≤ Y (some j) ω) ∧
      ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, Y (some j) ω := by
  have ha : ∀ᵐ ω ∂P, 0 < Y none ω := by
    rw [ae_iff]
    have : {ω | ¬ 0 < Y none ω} = Y none ⁻¹' Set.Iic 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY none) measurableSet_Iic, h0]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have hb : ∀ᵐ ω ∂P, ∀ j, 0 ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ Y (some j) ω} = Y (some j) ⁻¹' Set.Iio 0 := by ext ω; simp
    rw [this, ← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have hindX : iIndepFun (fun j : ℕ => Y (some j)) P :=
    hind.precomp (g := fun j : ℕ => (some j : Option ℕ)) (Option.some_injective _)
  have hc : ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ Y (some j) ω := by
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ Y (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), Y (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hindX.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (Y (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (hY _) measurableSet_Iio, h1 j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  filter_upwards [ha, hb, hc] with ω hω1 hω2 hω3
  refine ⟨hω1, hω2, fun t => ?_⟩
  have hfin := diverge _ hω2 ε hε hω3 0 t
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine ⟨N + 1, ?_⟩
  by_contra hcon
  have : N + 1 ∈ {k : ℕ | 0 + ∑ j ∈ Finset.range k, Y (some j) ω ≤ t} := by
    simp only [Set.mem_ofPred_eq, zero_add]; exact not_lt.mp hcon
  have := hN this; omega
end single

lemma measurable_natCard {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => eqCount (R ω) (fun j => X j ω) t) := by
  unfold eqCount
  apply measurable_natCard (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const


abbrev D := (ℕ → ℝ) × ℝ

noncomputable def L (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure D :=
  (Measure.infinitePi (fun _ : ℕ => μ)).prod volume

def Rg : Set D := {d | 0 < d.2 ∧ d.2 < d.1 0}

noncomputable def M (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measure D :=
  ENNReal.ofReal (rate μ) • (L μ).restrict Rg

def piv (d : D) : Option ℕ → ℝ := fun o => Option.elim o d.2 (fun j => d.1 (j + 1))

noncomputable def nu (μ : Measure ℝ) : Option ℕ → Measure ℝ := fun o => Option.elim o (eqLaw μ) (fun _ => μ)

lemma measurableSet_Rg : MeasurableSet Rg :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst))

lemma measurable_piv : Measurable piv := by
  rw [measurable_pi_iff]; intro o
  cases o with
  | none => exact measurable_snd
  | some j => exact (measurable_pi_apply (j + 1)).comp measurable_fst

lemma prod_option (f : Option ℕ → ENNReal) (s : Finset (Option ℕ)) :
    ∏ o ∈ s, f o = (if none ∈ s then f none else 1) * ∏ j ∈ Finset.eraseNone s, f (some j) := by
  rw [Finset.prod_eraseNone, ← Finset.prod_ite_eq' s none (fun _ => f none), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro o _
  cases o <;> simp

lemma rate_nonneg {μS : Measure ℝ} (hS : IsTimeLaw μS) : 0 ≤ rate μS := by
  unfold rate mean; exact inv_nonneg.mpr hS.mean_pos.le

section law
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

instance nu_prob [IsProbabilityMeasure (eqLaw μ)] (o : Option ℕ) : IsProbabilityMeasure (nu μ o) := by
  cases o <;> simp only [nu, Option.elim] <;> infer_instance

lemma eqLaw_apply_set (hμ : IsTimeLaw μ) (A : Set ℝ) (hA : MeasurableSet A) :
    eqLaw μ A = ENNReal.ofReal (rate μ) * ∫⁻ r in A ∩ Set.Ioi 0, μ (Set.Ioi r) := by
  unfold eqLaw
  rw [withDensity_apply _ hA, Measure.restrict_restrict hA]
  have hdm : Measurable (fun z : ℝ => μ (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  rw [← lintegral_const_mul _ hdm]
  apply lintegral_congr; intro z
  rw [ENNReal.ofReal_mul (rate_nonneg hμ), ENNReal.ofReal_toReal (measure_ne_top _ _)]

lemma section_meas (r : ℝ) (s' : Finset ℕ) (tt : ℕ → Set ℝ) (htt : ∀ j, MeasurableSet (tt j)) :
    Measure.infinitePi (fun _ : ℕ => μ) {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ tt j} =
      μ (Set.Ioi r) * ∏ j ∈ s', μ (tt j) := by
  classical
  set g : ℕ → Set ℝ := fun n => if n = 0 then Set.Ioi r else tt (n - 1) with hg
  have e : {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ tt j} =
      Set.pi (↑(insert 0 (s'.map ⟨Nat.succ, Nat.succ_injective⟩))) g := by
    ext Y
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_insert, Finset.coe_map,
      Set.mem_insert_iff, Set.mem_image, Finset.mem_coe, Function.Embedding.coeFn_mk, hg]
    constructor
    · rintro ⟨h1, h2⟩ n hn
      rcases hn with rfl | ⟨j, hj, rfl⟩
      · simpa using h1
      · simpa using h2 j hj
    · intro h
      refine ⟨by simpa using h 0 (Or.inl rfl), fun j hj => ?_⟩
      simpa using h (j + 1) (Or.inr ⟨j, hj, rfl⟩)
  rw [e, Measure.infinitePi_pi]
  · rw [Finset.prod_insert (by simp), Finset.prod_map]
    simp [hg]
  · intro n _; simp only [hg]; split_ifs
    · exact measurableSet_Ioi
    · exact htt _

theorem map_piv (hμ : IsTimeLaw μ) [IsProbabilityMeasure (eqLaw μ)] :
    (M μ).map piv = Measure.infinitePi (nu μ) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hsm : MeasurableSet ((s : Set (Option ℕ)).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_piv hsm]
  set A : Set ℝ := if none ∈ s then t none else Set.univ with hA
  have hAm : MeasurableSet A := by rw [hA]; split_ifs; exact ht _; exact MeasurableSet.univ
  set s' := Finset.eraseNone s
  set C := ∏ j ∈ s', μ (t (some j)) with hC
  have hpre : piv ⁻¹' ((s : Set (Option ℕ)).pi t) ∩ Rg =
      {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧ ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} := by
    ext d
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Rg,
      Set.mem_ofPred_eq, Set.mem_Ioi, hA, s', Finset.mem_eraseNone]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨?_, h2⟩, h3, fun j hj => h1 _ hj⟩
      split_ifs with h
      · exact h1 none h
      · trivial
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨fun o ho => ?_, h2, h3⟩
      cases o with
      | none => rw [if_pos ho] at h1; exact h1
      | some j => exact h4 j ho
  have hEm : MeasurableSet {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
      ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} := by
    have : {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧ ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} =
        Prod.snd ⁻¹' (A ∩ Set.Ioi 0) ∩ ({d : D | d.2 < d.1 0} ∩
          ⋂ j ∈ s', (fun d : D => d.1 (j + 1)) ⁻¹' t (some j)) := by ext d; simp
    rw [this]
    exact (measurable_snd (hAm.inter measurableSet_Ioi)).inter
      ((measurableSet_lt measurable_snd ((measurable_pi_apply 0).comp measurable_fst)).inter
        (Finset.measurableSet_biInter _ fun j _ =>
          ((measurable_pi_apply _).comp measurable_fst) (ht _)))
  rw [M, Measure.smul_apply, Measure.restrict_apply' measurableSet_Rg, hpre, L,
    Measure.prod_apply_symm hEm]
  have hsec : ∀ r : ℝ, Measure.infinitePi (fun _ : ℕ => μ)
      ((fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
        ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)}) =
      (A ∩ Set.Ioi 0).indicator (fun r => μ (Set.Ioi r) * C) r := by
    intro r
    by_cases hr : r ∈ A ∩ Set.Ioi 0
    · rw [Set.indicator_of_mem hr]
      have : (fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
          ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} =
          {Y : ℕ → ℝ | r < Y 0 ∧ ∀ j ∈ s', Y (j + 1) ∈ (fun j => t (some j)) j} := by
        ext Y; simp only [Set.mem_preimage, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨hr, h.1, h.2⟩⟩
      rw [this, section_meas r s' _ (fun j => ht _)]
    · rw [Set.indicator_of_notMem hr]
      have : (fun Y => (Y, r)) ⁻¹' {d : D | d.2 ∈ A ∩ Set.Ioi 0 ∧ d.2 < d.1 0 ∧
          ∀ j ∈ s', d.1 (j + 1) ∈ t (some j)} = ∅ := by
        ext Y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h; exact absurd h hr
      rw [this, measure_empty]
  simp_rw [hsec]
  have hdm : Measurable (fun z : ℝ => μ (Set.Ioi z)) := by
    apply Antitone.measurable
    intro a b hab; exact measure_mono (Set.Ioi_subset_Ioi hab)
  rw [lintegral_indicator (hAm.inter measurableSet_Ioi), lintegral_mul_const _ hdm,
    prod_option (fun o => nu μ o (t o)) s]
  have hnone : (if none ∈ s then nu μ none (t none) else 1) = eqLaw μ A := by
    rw [hA]; split_ifs
    · rfl
    · exact measure_univ.symm
  rw [hnone, eqLaw_apply_set hμ A hAm, mul_assoc]
  rfl

end law

def rv (k j : ℕ) : ℕ := if j ≤ k then k - j else j

lemma rv_rv (k j : ℕ) : rv k (rv k j) = j := by unfold rv; split_ifs <;> omega

def rvE (k : ℕ) : ℕ ≃ ℕ := ⟨rv k, rv k, rv_rv k, rv_rv k⟩

def pt (d : D) (k : ℕ) : ℝ := d.2 + ∑ l ∈ Finset.range k, d.1 (l + 1)

def Tk (t : ℝ) (k : ℕ) (d : D) : D := if k = 0 then d else (fun j => d.1 (rv k j), t - pt d (k - 1))

lemma measurable_pt (k : ℕ) : Measurable (fun d : D => pt d k) :=
  measurable_snd.add (Finset.measurable_sum _ fun l _ => (measurable_pi_apply _).comp measurable_fst)

lemma measurable_Tk (t : ℝ) (k : ℕ) : Measurable (Tk t k) := by
  unfold Tk
  split_ifs
  · exact measurable_id
  · refine Measurable.prodMk ?_ (measurable_const.sub (measurable_pt _))
    rw [measurable_pi_iff]; intro j; exact (measurable_pi_apply _).comp measurable_fst

section pres
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma perm_pres (k : ℕ) : MeasurePreserving (fun Y : ℕ → ℝ => fun j => Y (rv k j))
    (Measure.infinitePi fun _ : ℕ => μ) (Measure.infinitePi fun _ : ℕ => μ) := by
  have e : (fun Y : ℕ → ℝ => fun j => Y (rv k j)) =
      ⇑(MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) (rvE k)) := by
    funext Y j
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]
    rfl
  rw [e]
  exact ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => μ) (rvE k)⟩

lemma Tk_pres (t : ℝ) (k : ℕ) : MeasurePreserving (Tk t k) (L μ) (L μ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have : Tk t 0 = id := by funext d; simp [Tk]
    rw [this]; exact MeasurePreserving.id _
  set φ : (ℕ → ℝ) → ℝ := fun Y => ∑ l ∈ Finset.range (k - 1), Y (l + 1) with hφ
  have hφm : Measurable φ := Finset.measurable_sum _ fun l _ => measurable_pi_apply _
  have h1 : MeasurePreserving (fun p : D => (id p.1, (fun Y r => (t - φ Y) - r) p.1 p.2))
      (L μ) (L μ) := by
    unfold L
    refine MeasurePreserving.skew_product (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ)) (g := fun Y r => (t - φ Y) - r) (MeasurePreserving.id (Measure.infinitePi fun _ : ℕ => μ)) ?_ ?_
    · exact ((measurable_const.sub (hφm.comp measurable_fst)).sub measurable_snd)
    · exact Filter.Eventually.of_forall fun Y => (Measure.measurePreserving_sub_left volume _).map_eq
  have h2 : MeasurePreserving (Prod.map (fun Y : ℕ → ℝ => fun j => Y (rv k j)) id) (L μ) (L μ) :=
    (perm_pres k).prod (MeasurePreserving.id volume)
  have e : Tk t k = Prod.map (fun Y : ℕ → ℝ => fun j => Y (rv k j)) id ∘
      (fun p : D => (id p.1, (fun Y r => (t - φ Y) - r) p.1 p.2)) := by
    funext d
    simp only [Tk, if_neg hk.ne', Function.comp, Prod.map, id, pt, hφ]
    congr 1; ring
  rw [e]; exact h2.comp h1

end pres

open Classical in
noncomputable def kk (t : ℝ) (d : D) : ℕ := if h : ∃ k, t < pt d k then Nat.find h else 0

noncomputable def T (t : ℝ) (d : D) : D := Tk t (kk t d) d

lemma kk_eq_iff (t : ℝ) (d : D) (k : ℕ) : kk t d = k ↔
    (t < pt d k ∧ ∀ k' < k, pt d k' ≤ t) ∨ (k = 0 ∧ ∀ k', pt d k' ≤ t) := by
  classical
  unfold kk
  split_ifs with h
  · rw [Nat.find_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, fun k' hk' => not_lt.mp (h2 k' hk')⟩
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact ⟨h1, fun k' hk' => not_lt.mpr (h2 k' hk')⟩
      · obtain ⟨k0, hk0⟩ := h; exact absurd (h2 k0) (not_le.mpr hk0)
  · push Not at h
    constructor
    · rintro rfl; exact Or.inr ⟨rfl, h⟩
    · rintro (⟨h1, _⟩ | ⟨rfl, _⟩)
      · exact absurd (h k) (not_le.mpr h1)
      · rfl

lemma measurableSet_kk (t : ℝ) (k : ℕ) : MeasurableSet {d : D | kk t d = k} := by
  have : {d : D | kk t d = k} = ({d : D | t < pt d k} ∩ ⋂ k' ∈ Finset.range k, {d : D | pt d k' ≤ t}) ∪
      (if k = 0 then ⋂ k', {d : D | pt d k' ≤ t} else ∅) := by
    ext d
    simp only [Set.mem_ofPred_eq, kk_eq_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Finset.mem_range]
    split_ifs with hk
    · simp [hk]
    · simp [hk]
  rw [this]
  refine MeasurableSet.union ((measurableSet_lt measurable_const (measurable_pt k)).inter
    (Finset.measurableSet_biInter _ fun k' _ => measurableSet_le (measurable_pt k') measurable_const)) ?_
  split_ifs
  · exact MeasurableSet.iInter fun k' => measurableSet_le (measurable_pt k') measurable_const
  · exact MeasurableSet.empty

lemma measurable_kk (t : ℝ) : Measurable (kk t) :=
  measurable_to_countable' fun k => measurableSet_kk t k

lemma measurable_T (t : ℝ) : Measurable (T t) := by
  have h : Measurable (fun p : D × ℕ => Tk t p.2 p.1) :=
    measurable_from_prod_countable_left fun k => measurable_Tk t k
  exact h.comp (measurable_id.prodMk (measurable_kk t))

lemma pt_mono (d : D) (hY : ∀ j, 0 ≤ d.1 j) {k k' : ℕ} (h : k ≤ k') : pt d k ≤ pt d k' := by
  unfold pt
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun l _ _ => hY (l + 1)) (f := fun l => d.1 (l + 1))
  linarith

lemma pt_succ (d : D) (k : ℕ) : pt d (k + 1) = pt d k + d.1 (k + 1) := by
  unfold pt; rw [Finset.sum_range_succ]; ring

lemma kk_iff_pos (t : ℝ) (d : D) (hY : ∀ j, 0 ≤ d.1 j) (k : ℕ) (hk : 1 ≤ k) :
    kk t d = k ↔ pt d (k - 1) ≤ t ∧ t < pt d k := by
  rw [kk_eq_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h, _⟩)
    · exact ⟨h2 _ (by omega), h1⟩
    · omega
  · rintro ⟨h1, h2⟩
    exact Or.inl ⟨h2, fun k' hk' => le_trans (pt_mono d hY (by omega)) h1⟩

lemma Tk_fst (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) (j : ℕ) : (Tk t k d).1 j = d.1 (rv k j) := by
  simp [Tk, show k ≠ 0 by omega]

lemma Tk_snd (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) : (Tk t k d).2 = t - pt d (k - 1) := by
  simp [Tk, show k ≠ 0 by omega]

lemma rv_le (k l : ℕ) (h : l ≤ k) : rv k l = k - l := by simp [rv, h]

/-- points of the reversed configuration -/
lemma pt_Tk (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) (j : ℕ) (hj : j + 1 ≤ k) :
    pt (Tk t k d) j = t - pt d (k - 1 - j) := by
  have hs : ∑ l ∈ Finset.range j, (Tk t k d).1 (l + 1) = ∑ l ∈ Finset.range j, d.1 (k - 1 - l) := by
    apply Finset.sum_congr rfl; intro l hl
    simp only [Finset.mem_range] at hl
    rw [Tk_fst t k hk, rv_le k (l + 1) (by omega)]; exact congrArg d.1 (by omega)
  have hsplit : ∑ l ∈ Finset.range (k - 1), d.1 (l + 1) =
      ∑ l ∈ Finset.range (k - 1 - j), d.1 (l + 1) + ∑ l ∈ Finset.range j, d.1 (k - 1 - l) := by
    have := Finset.sum_range_add_sum_Ico (fun l => d.1 (l + 1)) (show k - 1 - j ≤ k - 1 by omega)
    rw [← this]; congr 1
    rw [Finset.sum_Ico_eq_sum_range, show k - 1 - (k - 1 - j) = j by omega,
      ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl; intro l hl; simp only [Finset.mem_range] at hl
    exact congrArg d.1 (by omega)
  have e : pt (Tk t k d) j = (Tk t k d).2 + ∑ l ∈ Finset.range j, (Tk t k d).1 (l + 1) := rfl
  rw [e, hs, Tk_snd t k hk]
  simp only [pt]
  rw [hsplit]; ring

lemma pt_Tk_last (t : ℝ) (k : ℕ) (hk : 1 ≤ k) (d : D) : pt (Tk t k d) k = t - d.2 + d.1 0 := by
  have h1 := pt_Tk t k hk d (k - 1) (by omega)
  have : k = (k - 1) + 1 := by omega
  rw [this, pt_succ, ← this, h1, Tk_fst t k hk]
  unfold rv; rw [if_pos (by omega), show k - 1 - (k - 1) = 0 by omega, show k - k = 0 by omega]
  simp [pt]

section pres2
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

lemma ae_nonneg (hμ : IsTimeLaw μ) : ∀ᵐ d ∂(L μ), ∀ j, 0 ≤ d.1 j := by
  have h0 : ∀ᵐ x ∂μ, 0 ≤ x := by
    rw [ae_iff]
    have : {x : ℝ | ¬ 0 ≤ x} = Set.Iio 0 := by ext x; simp
    rw [this]; exact hμ.nonneg
  have h1 : ∀ᵐ Y ∂(Measure.infinitePi fun _ : ℕ => μ), ∀ j, 0 ≤ Y j := by
    rw [ae_all_iff]; intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).quasiMeasurePreserving.ae h0
  exact Measure.quasiMeasurePreserving_fst.ae h1

lemma ae_ne_graph (c : (ℕ → ℝ) → ℝ) (hc : Measurable c) : ∀ᵐ d ∂(L μ), d.2 ≠ c d.1 := by
  unfold L
  have hE : MeasurableSet {d : D | ¬ d.2 ≠ c d.1} := by
    simp only [ne_eq, not_not]; exact measurableSet_eq_fun measurable_snd (hc.comp measurable_fst)
  rw [ae_iff, Measure.prod_apply hE]
  have h : ∀ Y, volume (Prod.mk Y ⁻¹' {d : D | ¬ d.2 ≠ c d.1}) = 0 := fun Y => by
    have : Prod.mk Y ⁻¹' {d : D | ¬ d.2 ≠ c d.1} = {c Y} := by ext r; simp
    rw [this, measure_singleton]
  simp [h]

lemma ae_Tk (hμ : IsTimeLaw μ) (t : ℝ) (k : ℕ) :
    ∀ᵐ d ∂(L μ), (d ∈ Rg ∩ {d : D | kk t d = k} ↔ Tk t k d ∈ Rg ∩ {d : D | kk t d = k}) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Filter.Eventually.of_forall fun d => by simp [Tk]
  filter_upwards [ae_nonneg hμ, ae_ne_graph (μ := μ) (fun _ => 0) measurable_const,
    ae_ne_graph (μ := μ) (fun Y => t - ∑ l ∈ Finset.range (k - 1), Y (l + 1))
      (measurable_const.sub (Finset.measurable_sum _ fun l _ => measurable_pi_apply _))]
    with d hY h0 hpt
  have hY' : ∀ j, 0 ≤ (Tk t k d).1 j := fun j => by rw [Tk_fst t k hk]; exact hY _
  simp only [Set.mem_inter_iff, Rg, Set.mem_ofPred_eq]
  rw [kk_iff_pos t d hY k hk, kk_iff_pos t _ hY' k hk, pt_Tk t k hk d (k - 1) (by omega),
    pt_Tk_last t k hk d, Tk_snd t k hk, Tk_fst t k hk]
  have e1 : rv k 0 = k := by simp [rv]
  have e2 : k - 1 - (k - 1) = 0 := by omega
  rw [e1, e2]
  have hk1 : pt d k = pt d (k - 1) + d.1 k := by
    have : k = (k - 1) + 1 := by omega
    conv_lhs => rw [this]
    rw [pt_succ, ← this]
  have hp0 : pt d 0 = d.2 := by simp [pt]
  rw [hk1, hp0]
  have hne : pt d (k - 1) ≠ t := by
    intro h; apply hpt; unfold pt at h; linarith
  have h0' : d.2 ≠ 0 := h0
  constructor
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩
    refine ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
    rcases lt_or_eq_of_le a3 with h | h
    · linarith
    · exact absurd h hne
  · rintro ⟨⟨a1, a2⟩, a3, a4⟩
    refine ⟨⟨?_, by linarith⟩, by linarith, by linarith⟩
    rcases lt_or_eq_of_le (show 0 ≤ d.2 by linarith) with h | h
    · exact h
    · exact absurd h.symm h0'

theorem T_pres (hμ : IsTimeLaw μ) (t : ℝ) : MeasurePreserving (T t) (M μ) (M μ) := by
  refine ⟨measurable_T t, ?_⟩
  ext B hB
  rw [Measure.map_apply (measurable_T t) hB]
  simp only [M, Measure.smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply ((measurable_T t) hB), Measure.restrict_apply hB]
  congr 1
  have hPm := measurableSet_kk t
  have decomp : ∀ E : Set D, E ∩ Rg = ⋃ k, E ∩ (Rg ∩ {d : D | kk t d = k}) := by
    intro E; ext d; simp
  have hdisj : ∀ E : Set D, Pairwise (Function.onFun Disjoint fun k => E ∩ (Rg ∩ {d : D | kk t d = k})) := by
    intro E i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro d ⟨_, _, h1⟩ ⟨_, _, h2⟩
    exact hij (h1.symm.trans h2)
  rw [decomp, decomp B, measure_iUnion (hdisj _) (fun k => ((measurable_T t) hB).inter
      (measurableSet_Rg.inter (hPm k))),
    measure_iUnion (hdisj _) (fun k => hB.inter (measurableSet_Rg.inter (hPm k)))]
  congr 1; funext k
  have e1 : T t ⁻¹' B ∩ (Rg ∩ {d : D | kk t d = k}) = Tk t k ⁻¹' B ∩ (Rg ∩ {d : D | kk t d = k}) := by
    ext d; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, h2, rfl⟩
    · rintro ⟨h1, h2, rfl⟩; exact ⟨h1, h2, rfl⟩
  rw [e1]
  have hae : (Rg ∩ {d : D | kk t d = k} : Set D) =ᵐ[L μ] Tk t k ⁻¹' (Rg ∩ {d : D | kk t d = k}) := by
    filter_upwards [ae_Tk hμ t k] with d hd
    exact propext hd
  rw [measure_congr ((Filter.EventuallyEq.refl _ _).inter hae), ← Set.preimage_inter,
    (Tk_pres t k).measure_preimage ((hB.inter (measurableSet_Rg.inter (hPm k))).nullMeasurableSet)]

end pres2

noncomputable def cntd (d : D) (u : ℝ) : ℕ := eqCount d.2 (fun j => d.1 (j + 1)) u

lemma natCard_filter (P : ℕ → Prop) [DecidablePred P] (K : ℕ) (h : ∀ k, P k → k < K) :
    Nat.card {k // P k} = ((Finset.range K).filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun k => by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk => ⟨h k hk, hk⟩, fun hk => hk.2⟩)

lemma cntd_eq (d : D) (hY : ∀ j, 0 ≤ d.1 j) (u : ℝ) (K : ℕ) (hK : u < pt d K) :
    cntd d u = ((Finset.range K).filter (fun k => pt d k ≤ u)).card := by
  classical
  unfold cntd eqCount
  exact natCard_filter (fun k => pt d k ≤ u) K (fun k hk => by
    by_contra hc
    have := pt_mono d hY (not_lt.mp hc)
    change pt d k ≤ u at hk
    linarith)

lemma kk_spec (t : ℝ) (d : D) (h : ∃ k, t < pt d k) :
    t < pt d (kk t d) ∧ ∀ k < kk t d, pt d k ≤ t := by
  have := (kk_eq_iff t d (kk t d)).mp rfl
  rcases this with h1 | ⟨_, h2⟩
  · exact h1
  · obtain ⟨k, hk⟩ := h; exact absurd (h2 k) (not_le.mpr hk)

lemma rev_count (t : ℝ) (d : D) (hY : ∀ j, 0 ≤ d.1 j) (hR : d ∈ Rg) (hdiv : ∃ K, t < pt d K)
    (s s'' : ℝ) (hs0 : 0 ≤ s) (hss : s < s'') (hs't : s'' ≤ t)
    (hgap : ∀ k, pt d k ≤ t → s < pt d k → s'' ≤ pt d k) :
    (cntd d t : ℝ) - cntd d s = cntd (T t d) (t - s'') := by
  classical
  obtain ⟨hK1, hK2⟩ := kk_spec t d hdiv
  set K := kk t d with hKdef
  have ct : cntd d t = K := by
    rw [cntd_eq d hY t K hK1, Finset.filter_true_of_mem (fun k hk => hK2 k (Finset.mem_range.mp hk)),
      Finset.card_range]
  have cs : cntd d s = ((Finset.range K).filter (fun k => pt d k ≤ s)).card :=
    cntd_eq d hY s K (by linarith)
  have lhs : (cntd d t : ℝ) - cntd d s = ((Finset.range K).filter (fun k => s < pt d k)).card := by
    rw [ct, cs]
    have := Finset.card_filter_add_card_filter_not (s := Finset.range K) (fun k => pt d k ≤ s)
    rw [Finset.card_range] at this
    have e : (Finset.range K).filter (fun k => ¬ pt d k ≤ s) = (Finset.range K).filter (fun k => s < pt d k) :=
      Finset.filter_congr (fun k _ => not_le)
    rw [e] at this
    have h3 : (((Finset.range K).filter (fun k => pt d k ≤ s)).card : ℝ) +
        ((Finset.range K).filter (fun k => s < pt d k)).card = K := by exact_mod_cast this
    linarith
  rw [lhs]
  rcases Nat.eq_zero_or_pos K with hK0 | hKpos
  · have hT : T t d = d := by simp [T, ← hKdef, hK0, Tk]
    rw [hT, cntd_eq d hY (t - s'') K (by linarith), hK0]; simp
  have hTd : T t d = Tk t K d := rfl
  have hY' : ∀ j, 0 ≤ (Tk t K d).1 j := fun j => by rw [Tk_fst t K hKpos]; exact hY _
  have hlast : t - s'' < pt (Tk t K d) K := by
    have hR' : 0 < d.2 ∧ d.2 < d.1 0 := hR
    rw [pt_Tk_last t K hKpos]; linarith [hR'.1, hR'.2]
  rw [hTd, cntd_eq _ hY' (t - s'') K hlast]
  congr 1
  apply Finset.card_nbij' (fun j => K - 1 - j) (fun j => K - 1 - j)
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    refine ⟨by omega, ?_⟩
    rw [pt_Tk t K hKpos d (K - 1 - j) (by omega), show K - 1 - (K - 1 - j) = j by omega]
    have := hgap j (hK2 j hj.1) hj.2; linarith
  · intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj ⊢
    rw [pt_Tk t K hKpos d j (by omega)] at hj
    exact ⟨by omega, by linarith [hj.2]⟩
  · intro j hj; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    show K - 1 - (K - 1 - j) = j; omega
  · intro j hj; simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj
    show K - 1 - (K - 1 - j) = j; omega

section joint
variable {m : ℕ}

noncomputable def Fb (t : ℝ) (dj : D × (Fin m → D)) (s : ℝ) : ℝ :=
  ((cntd dj.1 t : ℝ) - cntd dj.1 s) - ∑ i, ((cntd (dj.2 i) t : ℝ) - cntd (dj.2 i) s)

noncomputable def Ff (dj : D × (Fin m → D)) (s : ℝ) : ℝ :=
  (cntd dj.1 s : ℝ) - ∑ i, (cntd (dj.2 i) s : ℝ)

noncomputable def TJ (t : ℝ) (dj : D × (Fin m → D)) : D × (Fin m → D) :=
  (T t dj.1, fun i => T t (dj.2 i))

def GoodD (t : ℝ) (d : D) : Prop := (∀ j, 0 ≤ d.1 j) ∧ d ∈ Rg ∧ ∃ K, t < pt d K

lemma gap_of (t s : ℝ) (d : D) (hd : GoodD t d) (Z : Finset ℝ)
    (hZ : ∀ k < kk t d, s < pt d k → pt d k ∈ Z) (s'' : ℝ) (hs'' : ∀ z ∈ Z, s'' ≤ z) :
    ∀ k, pt d k ≤ t → s < pt d k → s'' ≤ pt d k := by
  intro k hk1 hk2
  obtain ⟨hK1, _⟩ := kk_spec t d hd.2.2
  have hkK : k < kk t d := by
    by_contra hc
    have := pt_mono d hd.1 (not_lt.mp hc); linarith
  exact hs'' _ (hZ k hkK hk2)

lemma joint_path (t : ℝ) (dj : D × (Fin m → D)) (h1 : GoodD t dj.1) (h2 : ∀ i, GoodD t (dj.2 i))
    (s : ℝ) (hs0 : 0 ≤ s) (hst : s < t) :
    ∃ u, 0 ≤ u ∧ u ≤ t ∧ Fb t dj s = Ff (TJ t dj) u := by
  classical
  set Z : Finset ℝ := ((Finset.range (kk t dj.1)).image (pt dj.1) ∪
    Finset.univ.biUnion (fun i => (Finset.range (kk t (dj.2 i))).image (pt (dj.2 i)))).filter
      (fun z => s < z) with hZ
  have hZt : ∀ z ∈ Z, s < z ∧ z ≤ t := by
    intro z hz
    simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_univ, true_and] at hz
    refine ⟨hz.2, ?_⟩
    rcases hz.1 with ⟨k, hk, rfl⟩ | ⟨i, k, hk, rfl⟩
    · exact (kk_spec t _ h1.2.2).2 k hk
    · exact (kk_spec t _ (h2 i).2.2).2 k hk
  set s'' : ℝ := if h : Z.Nonempty then Z.min' h else t with hs''
  have hs1 : s < s'' := by
    simp only [hs'']; split_ifs with h
    · exact (hZt _ (Z.min'_mem h)).1
    · exact hst
  have hs2 : s'' ≤ t := by
    simp only [hs'']; split_ifs with h
    · exact (hZt _ (Z.min'_mem h)).2
    · exact le_rfl
  have hle : ∀ z ∈ Z, s'' ≤ z := by
    intro z hz
    have hne : Z.Nonempty := ⟨z, hz⟩
    simp only [hs'', dif_pos hne]; exact Z.min'_le z hz
  have g1 := gap_of t s dj.1 h1 Z (fun k hk hsk => by
    simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    exact ⟨Or.inl ⟨k, hk, rfl⟩, hsk⟩) s'' hle
  have g2 : ∀ i, ∀ k, pt (dj.2 i) k ≤ t → s < pt (dj.2 i) k → s'' ≤ pt (dj.2 i) k := fun i =>
    gap_of t s (dj.2 i) (h2 i) Z (fun k hk hsk => by
      simp only [hZ, Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_range,
        Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact ⟨Or.inr ⟨i, k, hk, rfl⟩, hsk⟩) s'' hle
  refine ⟨t - s'', by linarith, by linarith, ?_⟩
  unfold Fb Ff TJ
  simp only
  rw [rev_count t dj.1 h1.1 h1.2.1 h1.2.2 s s'' hs0 hs1 hs2 g1]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  exact rev_count t (dj.2 i) (h2 i).1 (h2 i).2.1 (h2 i).2.2 s s'' hs0 hs1 hs2 (g2 i)

lemma Fb_t (t : ℝ) (dj : D × (Fin m → D)) : Fb t dj t = 0 := by simp [Fb]

/-- backward sup is bounded by the positive part of the forward sup of the reversed data -/
lemma sup_le (t : ℝ) (ht : 0 ≤ t) (dj : D × (Fin m → D)) (h1 : GoodD t dj.1)
    (h2 : ∀ i, GoodD t (dj.2 i)) :
    supUpTo (Fb t dj) t ≤ max 0 (supUpTo (Ff (TJ t dj)) t) := by
  unfold supUpTo
  apply iSup₂_le
  rintro s ⟨hs0, hst⟩
  rcases lt_or_eq_of_le hst with hlt | rfl
  · obtain ⟨u, hu0, hut, he⟩ := joint_path t dj h1 h2 s hs0 hlt
    rw [he]
    exact le_max_of_le_right (le_iSup₂ (f := fun u (_ : 0 ≤ u ∧ u ≤ t) => (Ff (TJ t dj) u : EReal))
      u ⟨hu0, hut⟩)
  · rw [Fb_t]; exact le_max_left _ _

end joint

section lawV
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]

abbrev W (m : ℕ) := (Option ℕ → ℝ) × (Fin m → Option ℕ → ℝ)

noncomputable def Lam (m : ℕ) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)] : Measure (W m) :=
  (Measure.infinitePi (nu μA)).prod (Measure.pi fun _ : Fin m => Measure.infinitePi (nu μS))

noncomputable def nuJ (m : ℕ) (μA μS : Measure ℝ) : Option ℕ ⊕ (Fin m × Option ℕ) → Measure ℝ :=
  fun k => Sum.elim (fun o => nu μA o) (fun p => nu μS p.2) k

instance nuJ_prob (k : Option ℕ ⊕ (Fin m × Option ℕ)) : IsProbabilityMeasure (nuJ m μA μS k) := by
  cases k <;> simp only [nuJ, Sum.elim_inl, Sum.elim_inr] <;> infer_instance

def Rf (z : Option ℕ ⊕ (Fin m × Option ℕ) → ℝ) : W m := (fun o => z (Sum.inl o), fun i o => z (Sum.inr (i, o)))
def Rinv (w : W m) : Option ℕ ⊕ (Fin m × Option ℕ) → ℝ := fun k => Sum.elim w.1 (fun p => w.2 p.1 p.2) k

lemma measurable_Rf : Measurable (Rf (m := m)) := by
  unfold Rf
  refine Measurable.prodMk ?_ ?_
  · rw [measurable_pi_iff]; intro o; exact measurable_pi_apply _
  · rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; intro o; exact measurable_pi_apply _

lemma measurable_Rinv : Measurable (Rinv (m := m)) := by
  rw [measurable_pi_iff]; intro k
  cases k with
  | inl o => exact (measurable_pi_apply o).comp measurable_fst
  | inr p => exact (measurable_pi_apply p.2).comp ((measurable_pi_apply p.1).comp measurable_snd)

lemma Rf_Rinv (w : W m) : Rf (Rinv w) = w := rfl

lemma Lam_map_Rinv : (Lam m μA μS).map Rinv = Measure.infinitePi (nuJ m μA μS) := by
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hsm : MeasurableSet ((s : Set (Option ℕ ⊕ (Fin m × Option ℕ))).pi t) :=
    MeasurableSet.pi s.countable_toSet (fun i _ => ht i)
  rw [Measure.map_apply measurable_Rinv hsm]
  set r := s.toRight
  set ti : Fin m → Finset (Option ℕ) := fun i => (r.filter (fun p => p.1 = i)).image Prod.snd with hti
  have hr : ∀ p : Fin m × Option ℕ, p ∈ r ↔ p.1 ∈ (Finset.univ : Finset (Fin m)) ∧ p.2 ∈ ti p.1 := by
    intro p; simp only [hti, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
    constructor
    · intro hp; exact ⟨p, ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq1⟩, hq2⟩
      have : q = p := Prod.ext hq1 hq2
      rw [← this]; exact hq
  have hpre : Rinv ⁻¹' ((s : Set (Option ℕ ⊕ (Fin m × Option ℕ))).pi t) =
      ((s.toLeft : Set (Option ℕ)).pi (fun o => t (Sum.inl o))) ×ˢ
        (Set.univ.pi (fun i => ((ti i : Set (Option ℕ)).pi (fun o => t (Sum.inr (i, o)))))) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ,
      true_implies, Finset.mem_toLeft]
    constructor
    · intro h
      refine ⟨fun o ho => h _ ho, fun i o ho => ?_⟩
      have : (i, o) ∈ r := (hr (i, o)).mpr ⟨Finset.mem_univ _, ho⟩
      exact h (Sum.inr (i, o)) (Finset.mem_toRight.mp this)
    · rintro ⟨h1, h2⟩ k hk
      cases k with
      | inl o => exact h1 o hk
      | inr p =>
        have := ((hr p).mp (Finset.mem_toRight.mpr hk)).2
        exact h2 p.1 p.2 this
  rw [hpre, Lam, Measure.prod_prod, Measure.pi_pi, Measure.infinitePi_pi _ (fun o _ => ht _)]
  simp_rw [Measure.infinitePi_pi _ (fun o _ => ht _)]
  rw [Finset.prod_sum_eq_prod_toLeft_mul_prod_toRight]
  congr 1
  rw [Finset.prod_finset_product' r Finset.univ ti hr (f := fun i o => nuJ m μA μS (Sum.inr (i, o)) (t (Sum.inr (i, o))))]
  rfl

end lawV

section target
variable {m : ℕ}

noncomputable def cntv (v : Option ℕ → ℝ) (u : ℝ) : ℕ := eqCount (v none) (fun j => v (some j)) u

noncomputable def FbW (t : ℝ) (w : W m) (s : ℝ) : ℝ :=
  ((cntv w.1 t : ℝ) - cntv w.1 s) - ∑ i, ((cntv (w.2 i) t : ℝ) - cntv (w.2 i) s)

noncomputable def FfW (w : W m) (s : ℝ) : ℝ := (cntv w.1 s : ℝ) - ∑ i, (cntv (w.2 i) s : ℝ)

def piJ (dj : D × (Fin m → D)) : W m := (piv dj.1, fun i => piv (dj.2 i))

lemma Fb_eq (t : ℝ) (dj : D × (Fin m → D)) : Fb t dj = FbW t (piJ dj) := rfl
lemma Ff_eq (dj : D × (Fin m → D)) : Ff dj = FfW (piJ dj) := rfl

noncomputable def Sc (t : ℝ) (f : ℝ → ℝ) : EReal :=
  max (f t : EReal) (⨆ q : ℚ, if 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t then (f q : EReal) else ⊥)

def RC (f : ℝ → ℝ) : Prop := ∀ s, ∃ δ > 0, ∀ u, s ≤ u → u < s + δ → f u = f s

lemma RC_const (c : ℝ) : RC (fun _ => c) := fun _ => ⟨1, one_pos, fun _ _ _ => rfl⟩

lemma RC.sub {f g : ℝ → ℝ} (hf : RC f) (hg : RC g) : RC (fun u => f u - g u) := by
  intro s
  obtain ⟨δ1, h1, hf'⟩ := hf s
  obtain ⟨δ2, h2, hg'⟩ := hg s
  refine ⟨min δ1 δ2, lt_min h1 h2, fun u hu1 hu2 => ?_⟩
  beta_reduce
  rw [hf' u hu1 (by linarith [min_le_left δ1 δ2]), hg' u hu1 (by linarith [min_le_right δ1 δ2])]

lemma RC_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (hf : ∀ i, RC (f i)) :
    RC (fun u => ∑ i ∈ S, f i u) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using RC_const 0
  | insert a S ha ih =>
    have h := (hf a).sub ((RC_const 0).sub ih)
    intro s
    obtain ⟨δ, hδ, hd⟩ := h s
    refine ⟨δ, hδ, fun u h1 h2 => ?_⟩
    have := hd u h1 h2
    simp only [Finset.sum_insert ha]
    simp only [zero_sub, sub_neg_eq_add] at this
    exact this

lemma supUpTo_eq_Sc (t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) (hf : RC f) : supUpTo f t = Sc t f := by
  unfold supUpTo Sc
  apply le_antisymm
  · apply iSup₂_le
    rintro s ⟨hs0, hst⟩
    rcases lt_or_eq_of_le hst with hlt | rfl
    · obtain ⟨δ, hδ, hd⟩ := hf s
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (show s < s + δ by linarith) hlt)
      have hfq := hd q hq1.le (lt_of_lt_of_le hq2 (min_le_left _ _))
      refine le_max_of_le_right (le_iSup_of_le q ?_)
      rw [if_pos ⟨by linarith, (lt_of_lt_of_le hq2 (min_le_right _ _)).le⟩, hfq]
    · exact le_max_left _ _
  · apply max_le
    · exact le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t) => (f s : EReal)) t ⟨ht, le_rfl⟩
    · apply iSup_le; intro q
      split_ifs with h
      · exact le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t) => (f s : EReal)) (q : ℝ) h
      · exact bot_le

def Gv (v : Option ℕ → ℝ) : Prop :=
  0 < v none ∧ (∀ j, 0 ≤ v (some j)) ∧ ∀ u : ℝ, ∃ K, u < ∑ j ∈ Finset.range K, v (some j)

lemma eqCount_eq_of (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j) (t : ℝ) (K : ℕ)
    (h1 : t < R + ∑ j ∈ Finset.range K, X j) (h2 : ∀ m < K, R + ∑ j ∈ Finset.range m, X j ≤ t) :
    eqCount R X t = K := by
  unfold eqCount
  have : {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t} = Set.Iio K := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_Iio]
    constructor
    · intro hk; by_contra hc
      have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (not_lt.mp hc))
        (fun i _ _ => hX i) (f := X)
      linarith
    · exact h2 k
  have h' : Nat.card {k : ℕ // R + ∑ j ∈ Finset.range k, X j ≤ t} = Nat.card (Set.Iio K) := by
    rw [← this]; rfl
  rw [h']; simp

lemma RC_cntv (v : Option ℕ → ℝ) (hv : Gv v) : RC (fun u => (cntv v u : ℝ)) := by
  classical
  intro s
  have hex : ∃ K, s < v none + ∑ j ∈ Finset.range K, v (some j) := by
    obtain ⟨K, hK⟩ := hv.2.2 s; exact ⟨K, by linarith [hv.1]⟩
  set K := Nat.find hex
  have hK := Nat.find_spec hex
  have hmin : ∀ k < K, v none + ∑ j ∈ Finset.range k, v (some j) ≤ s := fun k hk => by
    have := Nat.find_min hex hk; push Not at this; exact this
  refine ⟨v none + ∑ j ∈ Finset.range K, v (some j) - s, by linarith, fun u hu1 hu2 => ?_⟩
  unfold cntv
  beta_reduce
  rw [eqCount_eq_of _ _ hv.2.1 u K (by linarith) (fun k hk => le_trans (hmin k hk) hu1),
    eqCount_eq_of _ _ hv.2.1 s K hK hmin]

lemma RC_FbW (t : ℝ) (w : W m) (h1 : Gv w.1) (h2 : ∀ i, Gv (w.2 i)) : RC (FbW t w) := by
  have := ((RC_const (cntv w.1 t : ℝ)).sub (RC_cntv _ h1)).sub
    (RC_sum Finset.univ (fun i u => (cntv (w.2 i) t : ℝ) - cntv (w.2 i) u)
      (fun i => (RC_const _).sub (RC_cntv _ (h2 i))))
  exact this

lemma RC_FfW (w : W m) (h1 : Gv w.1) (h2 : ∀ i, Gv (w.2 i)) : RC (FfW w) :=
  (RC_cntv _ h1).sub (RC_sum Finset.univ (fun i u => (cntv (w.2 i) u : ℝ)) (fun i => RC_cntv _ (h2 i)))

lemma measurable_cntv (u : ℝ) : Measurable (fun v : Option ℕ → ℝ => cntv v u) :=
  measurable_eqCount (fun v : Option ℕ → ℝ => v none) (fun j v => v (some j))
    (measurable_pi_apply _) (fun j => measurable_pi_apply _) u

lemma measurable_FbW (t s : ℝ) : Measurable (fun w : W m => FbW t w s) := by
  unfold FbW
  have hc : ∀ u, Measurable (fun v : Option ℕ → ℝ => (cntv v u : ℝ)) := fun u =>
    measurable_from_top.comp (measurable_cntv u)
  refine ((hc t).comp measurable_fst |>.sub ((hc s).comp measurable_fst)).sub
    (Finset.measurable_sum _ fun i _ => ?_)
  exact ((hc t).comp ((measurable_pi_apply i).comp measurable_snd)).sub
    ((hc s).comp ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_FfW (s : ℝ) : Measurable (fun w : W m => FfW w s) := by
  unfold FfW
  have hc : ∀ u, Measurable (fun v : Option ℕ → ℝ => (cntv v u : ℝ)) := fun u =>
    measurable_from_top.comp (measurable_cntv u)
  exact ((hc s).comp measurable_fst).sub (Finset.measurable_sum _ fun i _ =>
    (hc s).comp ((measurable_pi_apply i).comp measurable_snd))

lemma measurable_Sc (t : ℝ) (f : W m → ℝ → ℝ) (hf : ∀ s, Measurable (fun w => f w s)) :
    Measurable (fun w => Sc t (f w)) := by
  unfold Sc
  refine Measurable.max (measurable_coe_real_ereal.comp (hf t)) (Measurable.iSup fun q => ?_)
  by_cases h : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ t
  · simp only [h, and_self, if_true]; exact measurable_coe_real_ereal.comp (hf q)
  · simp only [h, if_false]; exact measurable_const

end target

section aeGood
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]

lemma ae_Gv_single {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure (eqLaw μ)]
    (hμ : IsTimeLaw μ) : ∀ᵐ v ∂(Measure.infinitePi (nu μ)), Gv v := by
  have hind : iIndepFun (fun (o : Option ℕ) (v : Option ℕ → ℝ) => v o) (Measure.infinitePi (nu μ)) :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  exact good_single hμ (fun (o : Option ℕ) (v : Option ℕ → ℝ) => v o) (fun o => measurable_pi_apply o) hind
    (Measure.infinitePi_map_eval _ none) (fun j => Measure.infinitePi_map_eval _ (some j))

lemma ae_Gv_Lam (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) :
    ∀ᵐ w ∂(Lam m μA μS), Gv w.1 ∧ ∀ i, Gv (w.2 i) := by
  have h1 : ∀ᵐ w ∂(Lam m μA μS), Gv w.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_Gv_single hA)
  have h2' : ∀ᵐ x ∂(Measure.pi fun _ : Fin m => Measure.infinitePi (nu μS)), ∀ i, Gv (x i) := by
    rw [ae_all_iff]; intro i
    exact (measurePreserving_eval (fun _ : Fin m => Measure.infinitePi (nu μS)) i).quasiMeasurePreserving.ae
      (ae_Gv_single hS)
  have h2 : ∀ᵐ w ∂(Lam m μA μS), ∀ i, Gv (w.2 i) :=
    Measure.quasiMeasurePreserving_snd.ae h2'
  filter_upwards [h1, h2] with w a b using ⟨a, b⟩

end aeGood

section final
variable {m : ℕ} {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]

lemma M_prob {μ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure (eqLaw μ)]
    (hμ : IsTimeLaw μ) : IsProbabilityMeasure (M μ) := by
  constructor
  have h := congrArg (fun ν : Measure (Option ℕ → ℝ) => ν Set.univ) (map_piv hμ)
  rw [Measure.map_apply measurable_piv MeasurableSet.univ, Set.preimage_univ] at h
  rw [h, measure_univ]

lemma measurable_piJ : Measurable (piJ (m := m)) := by
  unfold piJ
  refine Measurable.prodMk (measurable_piv.comp measurable_fst) ?_
  rw [measurable_pi_iff]; intro i
  exact measurable_piv.comp ((measurable_pi_apply i).comp measurable_snd)

lemma law_V {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]
    (F : RenewalFamily Ω P m μA μS) :
    P.map (fun ω => (((fun o => F.arr o ω), fun i o => F.srv i o ω) : W m)) = Lam m μA μS := by
  set Z : Option ℕ ⊕ (Fin m × Option ℕ) → Ω → ℝ :=
    fun k ω => Sum.elim (fun j => F.arr j ω) (fun p => F.srv p.1 p.2 ω) k with hZ
  have hZm : ∀ k, Measurable (Z k) := by
    intro k; cases k with
    | inl o => exact F.measurable_arr o
    | inr p => exact F.measurable_srv p.1 p.2
  have h1 : P.map (fun ω k => Z k ω) = Measure.infinitePi (fun k => P.map (Z k)) :=
    F.indep_all.map_fun_eq_infinitePi_map hZm
  have h2 : (fun k => P.map (Z k)) = nuJ m μA μS := by
    funext k
    cases k with
    | inl o =>
      cases o with
      | none => exact F.law_arr_none
      | some j => exact F.law_arr_some j
    | inr p =>
      obtain ⟨i, o⟩ := p
      cases o with
      | none => exact F.law_srv_none i
      | some j => exact F.law_srv_some i j
  have hZf : Measurable (fun ω k => Z k ω) := measurable_pi_iff.mpr hZm
  have e : (fun ω => (((fun o => F.arr o ω), fun i o => F.srv i o ω) : W m)) =
      Rf ∘ (fun ω k => Z k ω) := rfl
  rw [e, ← Measure.map_map measurable_Rf hZf, h1, h2, ← Lam_map_Rinv,
    Measure.map_map measurable_Rf measurable_Rinv]
  have : Rf ∘ Rinv = (id : W m → W m) := by funext w; rfl
  rw [this, Measure.map_id]

theorem reversal (hm : 0 < m) (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} := by
  haveI : IsProbabilityMeasure (eqLaw μA) := by
    rw [← F.law_arr_none]; exact Measure.isProbabilityMeasure_map (F.measurable_arr none).aemeasurable
  haveI : IsProbabilityMeasure (eqLaw μS) := by
    rw [← F.law_srv_none ⟨0, hm⟩]
    exact Measure.isProbabilityMeasure_map (F.measurable_srv ⟨0, hm⟩ none).aemeasurable
  haveI := M_prob hA
  haveI := M_prob hS
  set V : Ω → W m := fun ω => ((fun o => F.arr o ω), fun i o => F.srv i o ω) with hVdef
  have hVm : Measurable V := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]; exact F.measurable_arr
    · rw [measurable_pi_iff]; intro i; rw [measurable_pi_iff]; exact F.measurable_srv i
  have hV : P.map V = Lam m μA μS := law_V F
  set MJ : Measure (D × (Fin m → D)) := (M μA).prod (Measure.pi fun _ : Fin m => M μS) with hMJ
  have hpiJ : MJ.map piJ = Lam m μA μS := by
    have e : (piJ : D × (Fin m → D) → W m) = Prod.map piv (fun y i => piv (y i)) := rfl
    have hpm : Measurable (fun (y : Fin m → D) (i : Fin m) => piv (y i)) := by
      rw [measurable_pi_iff]; intro i; exact measurable_piv.comp (measurable_pi_apply i)
    rw [e, hMJ, ← Measure.map_prod_map _ _ measurable_piv hpm, map_piv hA, Lam]
    congr 1
    haveI : ∀ i : Fin m, SigmaFinite ((M μS).map piv) := fun i => by rw [map_piv hS]; infer_instance
    rw [Measure.pi_map_pi (fun i => measurable_piv.aemeasurable)]
    simp_rw [map_piv hS]
  have hTJ : MeasurePreserving (TJ t) MJ MJ := by
    have e : (TJ t : D × (Fin m → D) → D × (Fin m → D)) = Prod.map (T t) (fun y i => T t (y i)) := rfl
    rw [e]
    exact (T_pres hA t).prod (measurePreserving_pi _ _ (fun i => T_pres hS t))
  -- events on W
  set Ebc : Set (W m) := {w | (x : EReal) ≤ Sc t (FbW t w)} with hEbc
  set Efc : Set (W m) := {w | (x : EReal) ≤ Sc t (FfW w)} with hEfc
  have hEbcm : MeasurableSet Ebc :=
    measurableSet_le measurable_const (measurable_Sc t _ (fun s => measurable_FbW t s))
  have hEfcm : MeasurableSet Efc :=
    measurableSet_le measurable_const (measurable_Sc t _ (fun s => measurable_FfW s))
  have hgoodP : ∀ᵐ ω ∂P, Gv (V ω).1 ∧ ∀ i, Gv ((V ω).2 i) :=
    ae_of_ae_map hVm.aemeasurable (by rw [hV]; exact ae_Gv_Lam hA hS)
  have hL : {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} =ᵐ[P] V ⁻¹' Ebc := by
    filter_upwards [hgoodP] with ω hω
    have : supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t =
        Sc t (FbW t (V ω)) := supUpTo_eq_Sc t ht.le _ (RC_FbW t (V ω) hω.1 hω.2)
    change ((x : EReal) ≤ supUpTo _ t) = ((x : EReal) ≤ Sc t (FbW t (V ω)))
    rw [this]
  have hR : {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t}
      =ᵐ[P] V ⁻¹' Efc := by
    filter_upwards [hgoodP] with ω hω
    have : supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t = Sc t (FfW (V ω)) :=
      supUpTo_eq_Sc t ht.le _ (RC_FfW (V ω) hω.1 hω.2)
    change ((x : EReal) ≤ supUpTo _ t) = ((x : EReal) ≤ Sc t (FfW (V ω)))
    rw [this]
  -- a.e. properties on MJ
  have hG1 : ∀ᵐ dj ∂MJ, Gv (piJ dj).1 ∧ ∀ i, Gv ((piJ dj).2 i) :=
    ae_of_ae_map measurable_piJ.aemeasurable (by rw [hpiJ]; exact ae_Gv_Lam hA hS)
  have hG2 : ∀ᵐ dj ∂MJ, Gv (piJ (TJ t dj)).1 ∧ ∀ i, Gv ((piJ (TJ t dj)).2 i) :=
    hTJ.quasiMeasurePreserving.ae hG1
  have hRgM : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ], ∀ᵐ d ∂(M μ), d ∈ Rg := by
    intro μ _
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Rg) _
  have hRg : ∀ᵐ dj ∂MJ, dj.1 ∈ Rg ∧ ∀ i, dj.2 i ∈ Rg := by
    have a1 : ∀ᵐ dj ∂MJ, dj.1 ∈ Rg := Measure.quasiMeasurePreserving_fst.ae hRgM
    have a2' : ∀ᵐ y ∂(Measure.pi fun _ : Fin m => M μS), ∀ i, y i ∈ Rg := by
      rw [ae_all_iff]; intro i
      exact (measurePreserving_eval (fun _ : Fin m => M μS) i).quasiMeasurePreserving.ae hRgM
    have a2 : ∀ᵐ dj ∂MJ, ∀ i, dj.2 i ∈ Rg := Measure.quasiMeasurePreserving_snd.ae a2'
    filter_upwards [a1, a2] with dj h1 h2 using ⟨h1, h2⟩
  have goodD : ∀ d : D, Gv (piv d) → d ∈ Rg → GoodD t d := by
    intro d hg hr
    have hr' : 0 < d.2 ∧ d.2 < d.1 0 := hr
    refine ⟨fun j => ?_, hr, ?_⟩
    · cases j with
      | zero => linarith
      | succ l => exact hg.2.1 l
    · obtain ⟨K, hK⟩ := hg.2.2 t
      exact ⟨K, by unfold pt; have : d.2 > 0 := hr'.1; simp only [piv, Option.elim] at hK; linarith⟩
  have hmono : piJ ⁻¹' Ebc ≤ᵐ[MJ] TJ t ⁻¹' (piJ ⁻¹' Efc) := by
    filter_upwards [hG1, hG2, hRg] with dj h1 h2 h3
    intro hdj
    change (x : EReal) ≤ Sc t (FbW t (piJ dj)) at hdj
    change (x : EReal) ≤ Sc t (FfW (piJ (TJ t dj)))
    have g1 : GoodD t dj.1 := goodD _ h1.1 h3.1
    have g2 : ∀ i, GoodD t (dj.2 i) := fun i => goodD _ (h1.2 i) (h3.2 i)
    rw [← supUpTo_eq_Sc t ht.le _ (RC_FbW t _ h1.1 h1.2), ← Fb_eq] at hdj
    rw [← supUpTo_eq_Sc t ht.le _ (RC_FfW _ h2.1 h2.2), ← Ff_eq]
    have hle := sup_le t ht.le dj g1 g2
    have hxle := le_trans hdj hle
    by_contra hc
    push Not at hc
    have : max 0 (supUpTo (Ff (TJ t dj)) t) < (x : EReal) :=
      max_lt (by exact_mod_cast hx) hc
    exact absurd hxle (not_le.mpr this)
  have key : P {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} ≤
      P {ω | (x : EReal) ≤ supUpTo (fun s => (F.Ae ω s : ℝ) - ∑ i, (F.Ne i ω s : ℝ)) t} := by
    rw [measure_congr hL, measure_congr hR, ← Measure.map_apply hVm hEbcm,
      ← Measure.map_apply hVm hEfcm, hV, ← hpiJ, Measure.map_apply measurable_piJ hEbcm,
      Measure.map_apply measurable_piJ hEfcm]
    calc MJ (piJ ⁻¹' Ebc) ≤ MJ (TJ t ⁻¹' (piJ ⁻¹' Efc)) := measure_mono_ae hmono
      _ = MJ (piJ ⁻¹' Efc) := hTJ.measure_preimage (measurable_piJ hEfcm).nullMeasurableSet
  exact ENNReal.toReal_mono (measure_ne_top _ _) key

end final

end RevAux
end GIGnBounds.Tail


namespace GIGnBounds.Tail
namespace Coup

variable {m : ℕ}

/-- start of slot `j` of server `i`: `w i + S i 0 + ⋯ + S i (j-1)` -/
def ep (w : Fin m → ℝ) (S : Fin m → ℕ → ℝ) (i : Fin m) (j : ℕ) : ℝ :=
  w i + ∑ l ∈ Finset.range j, S i l

open Classical in
noncomputable def cand (w : Fin m → ℝ) (S : Fin m → ℕ → ℝ) (p : Fin m → ℕ) (L : ℝ)
    (i : Fin m) : ℕ :=
  if h : ∃ j, p i ≤ j ∧ L ≤ ep w S i j then Nat.find h else p i

open Classical in
noncomputable def amin (hm : 0 < m) (f : Fin m → ℝ) : Fin m :=
  (Finset.univ.filter (fun i => ∀ i', f i ≤ f i')).min'
    (by
      obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' => hi i' (Finset.mem_univ _)⟩⟩)

lemma amin_spec (hm : 0 < m) (f : Fin m → ℝ) :
    (∀ i', f (amin hm f) ≤ f i') ∧ ∀ i, (∀ i', f i ≤ f i') → amin hm f ≤ i := by
  classical
  unfold amin
  constructor
  · have := Finset.min'_mem (Finset.univ.filter (fun i => ∀ i', f i ≤ f i')) (by
      obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image f ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' => hi i' (Finset.mem_univ _)⟩⟩)
    convert (Finset.mem_filter.mp this).2
  · intro i hi
    apply Finset.min'_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩

lemma amin_le (hm : 0 < m) (f : Fin m → ℝ) (i : Fin m) : f (amin hm f) ≤ f i :=
  (amin_spec hm f).1 i

def arr (T0 : ℝ) (a : ℕ → ℝ) (k : ℕ) : ℝ := T0 + ∑ j ∈ Finset.range k, a j

noncomputable def vst (hm : 0 < m) (T0 : ℝ) (a : ℕ → ℝ) (w : Fin m → ℝ)
    (S : Fin m → ℕ → ℝ) : ℕ → (Fin m → ℕ) × ℝ
  | 0 => (fun _ => 0, 0)
  | k + 1 =>
    let st := vst hm T0 a w S k
    let c := cand w S st.1 (max (arr T0 a k) st.2)
    let i := amin hm (fun i => ep w S i (c i))
    (Function.update st.1 i (c i + 1), ep w S i (c i))

section
variable (hm : 0 < m) (T0 : ℝ) (a : ℕ → ℝ) (w : Fin m → ℝ) (S : Fin m → ℕ → ℝ)

noncomputable def LL (k : ℕ) : ℝ := max (arr T0 a k) (vst hm T0 a w S k).2
noncomputable def CC (k : ℕ) : Fin m → ℕ := cand w S (vst hm T0 a w S k).1 (LL hm T0 a w S k)
noncomputable def srv (k : ℕ) : Fin m := amin hm (fun i => ep w S i (CC hm T0 a w S k i))
noncomputable def JJ (k : ℕ) : ℕ := CC hm T0 a w S k (srv hm T0 a w S k)
noncomputable def vv (k : ℕ) : ℝ := ep w S (srv hm T0 a w S k) (JJ hm T0 a w S k)
/-- service time of job `k` in the coupled queue -/
noncomputable def sv (k : ℕ) : ℝ := S (srv hm T0 a w S k) (JJ hm T0 a w S k)

lemma vst_succ (k : ℕ) : vst hm T0 a w S (k + 1) =
    (Function.update (vst hm T0 a w S k).1 (srv hm T0 a w S k) (JJ hm T0 a w S k + 1),
      vv hm T0 a w S k) := rfl

lemma vst_zero : vst hm T0 a w S 0 = (fun _ => 0, 0) := rfl

end

/-- good data -/
structure Good (T0 : ℝ) (a : ℕ → ℝ) (w : Fin m → ℝ) (S : Fin m → ℕ → ℝ) : Prop where
  T0pos : 0 < T0
  a_nn : ∀ k, 0 ≤ a k
  w_pos : ∀ i, 0 < w i
  S_nn : ∀ i j, 0 ≤ S i j
  divS : ∀ i (x : ℝ), ∃ j, x < ep w S i j
  divA : ∀ x : ℝ, ∃ k, x < arr T0 a k

section basic
variable {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S : Fin m → ℕ → ℝ}

lemma ep_succ (i : Fin m) (j : ℕ) : ep w S i (j + 1) = ep w S i j + S i j := by
  unfold ep; rw [Finset.sum_range_succ]; ring

lemma ep_zero (i : Fin m) : ep w S i 0 = w i := by simp [ep]

lemma ep_mono (hS : ∀ i j, 0 ≤ S i j) (i : Fin m) {j j' : ℕ} (h : j ≤ j') :
    ep w S i j ≤ ep w S i j' := by
  unfold ep
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun l _ _ => hS i l) (f := S i)
  linarith

lemma arr_succ (k : ℕ) : arr T0 a (k + 1) = arr T0 a k + a k := by
  unfold arr; rw [Finset.sum_range_succ]; ring

lemma arr_mono (ha : ∀ k, 0 ≤ a k) {k k' : ℕ} (h : k ≤ k') : arr T0 a k ≤ arr T0 a k' := by
  unfold arr
  have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
    (fun l _ _ => ha l) (f := a)
  linarith

lemma cand_spec (hS : ∀ i j, 0 ≤ S i j) (hdiv : ∀ i (x : ℝ), ∃ j, x < ep w S i j)
    (p : Fin m → ℕ) (L : ℝ) (i : Fin m) :
    p i ≤ cand w S p L i ∧ L ≤ ep w S i (cand w S p L i) ∧
      ∀ j, p i ≤ j → j < cand w S p L i → ep w S i j < L := by
  classical
  have h : ∃ j, p i ≤ j ∧ L ≤ ep w S i j := by
    obtain ⟨j, hj⟩ := hdiv i L
    exact ⟨max j (p i), le_max_right _ _, le_trans hj.le (ep_mono hS i (le_max_left _ _))⟩
  have e : cand w S p L i = Nat.find h := by unfold cand; rw [dif_pos h]
  rw [e]
  refine ⟨(Nat.find_spec h).1, (Nat.find_spec h).2, fun j hj hlt => ?_⟩
  have := Nat.find_min h hlt
  push Not at this
  exact this hj

lemma cand_mono (hS : ∀ i j, 0 ≤ S i j) (hdiv : ∀ i (x : ℝ), ∃ j, x < ep w S i j)
    (p p' : Fin m → ℕ) (L L' : ℝ) (i : Fin m) (hp : p i ≤ p' i) (hL : L ≤ L') :
    cand w S p L i ≤ cand w S p' L' i := by
  classical
  have h' := cand_spec hS hdiv p' L' i
  by_contra hc
  push Not at hc
  have := (cand_spec hS hdiv p L i).2.2 _ (le_trans hp h'.1) hc
  linarith [h'.2.1]

end basic


section job
variable (hm : 0 < m) {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S : Fin m → ℕ → ℝ}
  (hg : Good T0 a w S)
include hg

lemma CC_spec (k : ℕ) (i : Fin m) :
    (vst hm T0 a w S k).1 i ≤ CC hm T0 a w S k i ∧ LL hm T0 a w S k ≤ ep w S i (CC hm T0 a w S k i) ∧
      ∀ j, (vst hm T0 a w S k).1 i ≤ j → j < CC hm T0 a w S k i → ep w S i j < LL hm T0 a w S k :=
  cand_spec hg.S_nn hg.divS _ _ i

omit hg in
lemma vv_le (k : ℕ) (i : Fin m) : vv hm T0 a w S k ≤ ep w S i (CC hm T0 a w S k i) :=
  amin_le hm (fun i => ep w S i (CC hm T0 a w S k i)) i

lemma LL_le_vv (k : ℕ) : LL hm T0 a w S k ≤ vv hm T0 a w S k :=
  (CC_spec hm hg k _).2.1

lemma arr_le_vv (k : ℕ) : arr T0 a k ≤ vv hm T0 a w S k :=
  le_trans (le_max_left _ _) (LL_le_vv hm hg k)

omit hg in
lemma LL_succ_ge (k : ℕ) : vv hm T0 a w S k ≤ LL hm T0 a w S (k + 1) := by
  unfold LL; rw [vst_succ]; exact le_max_right _ _

lemma LL_mono_succ (k : ℕ) : LL hm T0 a w S k ≤ LL hm T0 a w S (k + 1) :=
  le_trans (LL_le_vv hm hg k) (LL_succ_ge hm k)

lemma vv_mono : Monotone (vv hm T0 a w S) := by
  apply monotone_nat_of_le_succ; intro k
  exact le_trans (LL_succ_ge hm k) (LL_le_vv hm hg (k + 1))

lemma LL_mono : Monotone (LL hm T0 a w S) :=
  monotone_nat_of_le_succ (LL_mono_succ hm hg)

lemma p_le_succ (k : ℕ) (i : Fin m) :
    (vst hm T0 a w S k).1 i ≤ (vst hm T0 a w S (k + 1)).1 i := by
  rw [vst_succ]
  by_cases h : i = srv hm T0 a w S k
  · subst h; simp only [Function.update_self]
    have := (CC_spec hm hg k (srv hm T0 a w S k)).1
    unfold JJ; omega
  · simp [Function.update_of_ne h]

lemma p_mono (i : Fin m) : Monotone (fun k => (vst hm T0 a w S k).1 i) :=
  monotone_nat_of_le_succ (fun k => p_le_succ hm hg k i)

lemma CC_mono (i : Fin m) : Monotone (fun k => CC hm T0 a w S k i) := by
  intro k k' hk
  exact cand_mono hg.S_nn hg.divS _ _ _ _ i (p_mono hm hg i hk) (LL_mono hm hg hk)

omit hg in
lemma p_succ_srv (k : ℕ) :
    (vst hm T0 a w S (k + 1)).1 (srv hm T0 a w S k) = JJ hm T0 a w S k + 1 := by
  rw [vst_succ]; simp

lemma JJ_lt (k k' : ℕ) (hk : k < k') (h : srv hm T0 a w S k = srv hm T0 a w S k') :
    JJ hm T0 a w S k < JJ hm T0 a w S k' := by
  have h1 := p_succ_srv (T0 := T0) (a := a) (w := w) (S := S) hm k
  have h2 := p_mono hm hg (srv hm T0 a w S k) (show k + 1 ≤ k' by omega)
  have h3 : (vst hm T0 a w S k').1 (srv hm T0 a w S k) ≤ CC hm T0 a w S k' (srv hm T0 a w S k) := by
    rw [h]; exact (CC_spec hm hg k' _).1
  simp only at h2
  rw [h1] at h2
  show JJ hm T0 a w S k < CC hm T0 a w S k' (srv hm T0 a w S k')
  rw [← h]; omega

omit hg in
lemma ep_JJ_succ (k : ℕ) :
    ep w S (srv hm T0 a w S k) (JJ hm T0 a w S k + 1) = vv hm T0 a w S k + sv hm T0 a w S k := by
  rw [ep_succ]; rfl

lemma sv_nn (k : ℕ) : 0 ≤ sv hm T0 a w S k := hg.S_nn _ _

end job

/-! ### counting functions on vectors -/

noncomputable def cnt {n : ℕ} (v : Fin n → ℝ) (y : ℝ) : ℕ :=
  (Finset.univ.filter (fun j => v j ≤ y)).card

lemma cnt_sortVec {n : ℕ} (v : Fin n → ℝ) (y : ℝ) : cnt (sortVec v) y = cnt v y := by
  unfold cnt sortVec
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp (Tuple.sort v) (fun j => if v j ≤ y then 1 else 0)

lemma work_mono {n : ℕ} (z : ℝ × (Fin n → ℝ)) (a s : ℕ → ℝ) (k : ℕ) :
    Monotone (work z a s k) := by
  cases k <;> (simp only [work]; exact Tuple.monotone_sort _)

lemma cnt_zero_of_lt {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) (hv : Monotone v) (y : ℝ)
    (hy : y < v ⟨0, h0⟩) : cnt v y = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  have : v ⟨0, h0⟩ ≤ v j := hv (Fin.mk_le_of_le_val (Nat.zero_le _))
  linarith

lemma cnt_pos {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) : 1 ≤ cnt v (v ⟨0, h0⟩) := by
  unfold cnt
  exact Finset.card_pos.mpr ⟨⟨0, h0⟩, by simp⟩

lemma min_le {n n' : ℕ} (V : Fin n → ℝ) (W : Fin n' → ℝ) (h0 : 0 < n) (h0' : 0 < n')
    (hV : Monotone V) (H : ∀ y, cnt W y ≤ cnt V y) : V ⟨0, h0⟩ ≤ W ⟨0, h0'⟩ := by
  have h1 := le_trans (cnt_pos W h0') (H _)
  unfold cnt at h1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact le_trans (hV (Fin.mk_le_of_le_val (Nat.zero_le _))) hj

lemma cnt_bump_gen {n : ℕ} (v : Fin n → ℝ) (i0 : Fin n) (s y : ℝ) :
    cnt (fun i => v i + (if i = i0 then s else 0)) y + (if v i0 ≤ y then 1 else 0) =
      cnt v y + (if v i0 + s ≤ y then 1 else 0) := by
  unfold cnt
  simp only [Finset.card_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
    ← Finset.add_sum_erase _ (fun j => if v j ≤ y then 1 else 0) (Finset.mem_univ i0)]
  have : ∑ x ∈ Finset.univ.erase i0, (if v x + (if x = i0 then s else 0) ≤ y then 1 else 0) =
      ∑ x ∈ Finset.univ.erase i0, (if v x ≤ y then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro x hx
    have : x ≠ i0 := (Finset.mem_erase.mp hx).1
    simp [this]
  rw [this]
  simp only [if_true]
  omega

lemma cnt_bump {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) (s y : ℝ) :
    cnt (fun i => v i + (if (i : ℕ) = 0 then s else 0)) y + (if v ⟨0, h0⟩ ≤ y then 1 else 0) =
      cnt v y + (if v ⟨0, h0⟩ + s ≤ y then 1 else 0) := by
  have e : (fun i : Fin n => v i + (if (i : ℕ) = 0 then s else 0)) =
      (fun i => v i + (if i = ⟨0, h0⟩ then s else 0)) := by
    funext i; congr 1; congr 1; apply propext; constructor
    · intro h; exact Fin.ext h
    · intro h; rw [h]
  rw [e]; exact cnt_bump_gen v ⟨0, h0⟩ s y

lemma cnt_step_gen {n : ℕ} (v b : Fin n → ℝ) (a y : ℝ) (hy : 0 ≤ y) :
    cnt (fun i => max (v i + b i - a) 0) y = cnt (fun i => v i + b i) (y + a) := by
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro i _
  rw [max_le_iff]
  constructor
  · rintro ⟨h, -⟩; linarith
  · intro h; exact ⟨by linarith, hy⟩

lemma cnt_neg {n : ℕ} (v : Fin n → ℝ) (y : ℝ) (hy : y < 0) :
    cnt (fun i => max (v i) 0) y = 0 := by
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  have := le_max_right (v j) 0
  linarith

lemma cnt_anti {n : ℕ} (v v' : Fin n → ℝ) (h : ∀ i, v i ≤ v' i) (y : ℝ) :
    cnt v' y ≤ cnt v y := by
  unfold cnt
  apply Finset.card_le_card
  intro i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hi; exact le_trans (h i) hi

lemma step_inv {n n' : ℕ} (V : Fin n → ℝ) (W : Fin n' → ℝ) (h0 : 0 < n) (h0' : 0 < n')
    (hV : Monotone V) (hW : Monotone W) (H : ∀ y, cnt W y ≤ cnt V y) (s a : ℝ) (hs : 0 ≤ s)
    (y : ℝ) :
    cnt (fun i => max (W i + (if (i : ℕ) = 0 then s else 0) - a) 0) y ≤
      cnt (fun i => max (V i + (if (i : ℕ) = 0 then s else 0) - a) 0) y := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [cnt_neg _ y hy]; exact Nat.zero_le _
  rw [cnt_step_gen _ _ _ _ hy, cnt_step_gen _ _ _ _ hy]
  have hVW := min_le V W h0 h0' hV H
  set y' := y + a
  have eV := cnt_bump V h0 s y'
  have eW := cnt_bump W h0' s y'
  have hH := H y'
  have zV : y' < V ⟨0, h0⟩ → cnt V y' = 0 := cnt_zero_of_lt V h0 hV y'
  have zW : y' < W ⟨0, h0'⟩ → cnt W y' = 0 := cnt_zero_of_lt W h0' hW y'
  by_cases c1 : V ⟨0, h0⟩ ≤ y' <;> by_cases c2 : V ⟨0, h0⟩ + s ≤ y' <;>
    by_cases c3 : W ⟨0, h0'⟩ ≤ y' <;> by_cases c4 : W ⟨0, h0'⟩ + s ≤ y' <;>
    simp only [c1, c2, c3, c4, if_true, if_false] at eV eW <;>
    first
    | omega
    | (exfalso; linarith)
    | (have := zV (by linarith); omega)
    | (have := zW (by linarith); omega)
    | (have := zV (by linarith); have := zW (by linarith); omega)

lemma sortVec_zero_eq {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) (i0 : Fin n)
    (hmin : ∀ i, v i0 ≤ v i) : sortVec v ⟨0, h0⟩ = v i0 := by
  apply le_antisymm
  · have hmono : Monotone (sortVec v) := Tuple.monotone_sort v
    have h1 := hmono (show (⟨0, h0⟩ : Fin n) ≤ (Tuple.sort v).symm i0 from
      Fin.mk_le_of_le_val (Nat.zero_le _))
    have h2 : sortVec v ((Tuple.sort v).symm i0) = v i0 := by
      unfold sortVec; simp
    rw [h2] at h1; exact h1
  · unfold sortVec; exact hmin _

lemma cnt_argmin_step {n : ℕ} (v : Fin n → ℝ) (h0 : 0 < n) (i0 : Fin n)
    (hmin : ∀ i, v i0 ≤ v i) (s a y : ℝ) :
    cnt (fun i => max (v i + (if i = i0 then s else 0) - a) 0) y =
      cnt (fun i => max (sortVec v i + (if (i : ℕ) = 0 then s else 0) - a) 0) y := by
  rcases lt_or_ge y 0 with hy | hy
  · rw [cnt_neg _ y hy, cnt_neg _ y hy]
  rw [cnt_step_gen _ _ _ _ hy, cnt_step_gen _ _ _ _ hy]
  have e1 := cnt_bump_gen v i0 s (y + a)
  have e2 := cnt_bump (sortVec v) h0 s (y + a)
  rw [cnt_sortVec, sortVec_zero_eq v h0 i0 hmin] at e2
  omega


noncomputable def rr (hm : 0 < m) (T0 : ℝ) (a : ℕ → ℝ) (w : Fin m → ℝ) (S : Fin m → ℕ → ℝ)
    (k : ℕ) (i : Fin m) : ℝ := ep w S i (CC hm T0 a w S k i) - arr T0 a k

section kw
variable (hm : 0 < m) {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S : Fin m → ℕ → ℝ}
  (hg : Good T0 a w S)
include hg

lemma rr_min (k : ℕ) (i : Fin m) : rr hm T0 a w S k (srv hm T0 a w S k) ≤ rr hm T0 a w S k i := by
  unfold rr
  have := vv_le (T0 := T0) (a := a) (w := w) (S := S) hm k i
  unfold vv JJ at this
  linarith

omit hg in
lemma rr_srv (k : ℕ) : rr hm T0 a w S k (srv hm T0 a w S k) = vv hm T0 a w S k - arr T0 a k := rfl

lemma rr_succ_ge (k : ℕ) (i : Fin m) :
    max (rr hm T0 a w S k i + (if i = srv hm T0 a w S k then sv hm T0 a w S k else 0) - a k) 0 ≤
      rr hm T0 a w S (k + 1) i := by
  have hge0 : 0 ≤ rr hm T0 a w S (k + 1) i := by
    unfold rr
    have h1 := (CC_spec hm hg (k + 1) i).2.1
    have h2 : arr T0 a (k + 1) ≤ LL hm T0 a w S (k + 1) := le_max_left _ _
    linarith
  refine max_le ?_ hge0
  unfold rr
  rw [arr_succ]
  by_cases h : i = srv hm T0 a w S k
  · rw [if_pos h]
    subst h
    have h1 := (CC_spec hm hg (k + 1) (srv hm T0 a w S k)).1
    rw [p_succ_srv] at h1
    have h2 := ep_mono hg.S_nn (w := w) (srv hm T0 a w S k) h1
    rw [ep_JJ_succ] at h2
    have h3 : ep w S (srv hm T0 a w S k) (CC hm T0 a w S k (srv hm T0 a w S k)) =
      vv hm T0 a w S k := rfl
    linarith
  · rw [if_neg h]
    have h1 := CC_mono hm hg i (Nat.le_succ k)
    have h2 := ep_mono hg.S_nn (w := w) i h1
    simp only at h2
    linarith

lemma rr_inv (k : ℕ) :
    ∀ y, cnt (rr hm T0 a w S k) y ≤ cnt (work (T0, w) a (sv hm T0 a w S) k) y := by
  induction k with
  | zero =>
    intro y
    simp only [work, cnt_sortVec]
    apply cnt_anti
    intro i
    refine max_le ?_ ?_
    · unfold rr
      have h1 := ep_mono hg.S_nn (w := w) i (Nat.zero_le (CC hm T0 a w S 0 i))
      rw [ep_zero] at h1
      have h2 : arr T0 a 0 = T0 := by simp [arr]
      rw [h2]; linarith
    · unfold rr
      have h1 := (CC_spec hm hg 0 i).2.1
      have h2 : arr T0 a 0 ≤ LL hm T0 a w S 0 := le_max_left _ _
      linarith
  | succ k ih =>
    intro y
    calc cnt (rr hm T0 a w S (k + 1)) y
        ≤ cnt (fun i => max (rr hm T0 a w S k i + (if i = srv hm T0 a w S k then sv hm T0 a w S k else 0)
            - a k) 0) y := cnt_anti _ _ (rr_succ_ge hm hg k) y
      _ = cnt (fun i => max (sortVec (rr hm T0 a w S k) i + (if (i : ℕ) = 0 then sv hm T0 a w S k else 0)
            - a k) 0) y := cnt_argmin_step _ hm _ (rr_min hm hg k) _ _ _
      _ ≤ cnt (fun i => max (work (T0, w) a (sv hm T0 a w S) k i +
            (if (i : ℕ) = 0 then sv hm T0 a w S k else 0) - a k) 0) y := by
          apply step_inv _ _ hm hm (work_mono _ _ _ _) (Tuple.monotone_sort _)
          · intro y; exact (cnt_sortVec (rr hm T0 a w S k) y).trans_le (ih y)
          · exact sv_nn hm hg k
      _ = cnt (work (T0, w) a (sv hm T0 a w S) (k + 1)) y := by
          simp only [work, cnt_sortVec]

lemma delay_le (k : ℕ) :
    delay (T0, w) a (sv hm T0 a w S) k ≤ vv hm T0 a w S k - arr T0 a k := by
  unfold delay
  rw [dif_pos hm]
  have h := min_le (work (T0, w) a (sv hm T0 a w S) k) (sortVec (rr hm T0 a w S k)) hm hm
    (work_mono _ _ _ _) (fun y => by rw [cnt_sortVec]; exact rr_inv hm hg k y)
  rw [sortVec_zero_eq _ hm _ (rr_min hm hg k), rr_srv] at h
  exact h

end kw


lemma natCard_filter (P : ℕ → Prop) [DecidablePred P] (K : ℕ) (h : ∀ k, P k → k < K) :
    Nat.card {k // P k} = ((Finset.range K).filter P).card := by
  rw [← Nat.card_eq_finsetCard]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun k => by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hk => ⟨h k hk, hk⟩, fun hk => hk.2⟩)

lemma natCard_lt (n : ℕ) : Nat.card {k : ℕ // k < n} = n := by
  rw [← Nat.card_congr Fin.equivSubtype, Nat.card_eq_fintype_card, Fintype.card_fin]

section lindley
variable (hm : 0 < m) {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S : Fin m → ℕ → ℝ}
  (hg : Good T0 a w S)

noncomputable def nA (u : ℝ) : ℕ := Nat.find (hg.divA u)
noncomputable def nN (i : Fin m) (u : ℝ) : ℕ := Nat.find (hg.divS i u)

lemma lt_nA_iff (u : ℝ) (k : ℕ) : k < nA hg u ↔ arr T0 a k ≤ u := by
  constructor
  · intro hk; have := Nat.find_min (hg.divA u) hk; push Not at this; exact this
  · intro hk; by_contra hc; push Not at hc
    have h1 := Nat.find_spec (hg.divA u)
    have h2 := arr_mono hg.a_nn (T0 := T0) hc
    unfold nA at h2; linarith

lemma lt_nN_iff (i : Fin m) (u : ℝ) (j : ℕ) : j < nN hg i u ↔ ep w S i j ≤ u := by
  constructor
  · intro hk; have := Nat.find_min (hg.divS i u) hk; push Not at this; exact this
  · intro hk; by_contra hc; push Not at hc
    have h1 := Nat.find_spec (hg.divS i u)
    have h2 := ep_mono hg.S_nn (w := w) i hc
    unfold nN at h2; linarith

lemma eqCount_A (u : ℝ) : eqCount T0 a u = nA hg u := by
  unfold eqCount
  exact (Nat.card_congr (Equiv.subtypeEquivRight (fun k => (lt_nA_iff hg u k).symm))).trans
    (natCard_lt _)

lemma eqCount_N (i : Fin m) (u : ℝ) : eqCount (w i) (S i) u = nN hg i u := by
  unfold eqCount
  exact (Nat.card_congr (Equiv.subtypeEquivRight (fun k => (lt_nN_iff hg i u k).symm))).trans
    (natCard_lt _)

lemma nN_mono (i : Fin m) {u u' : ℝ} (h : u ≤ u') : nN hg i u ≤ nN hg i u' := by
  by_contra hc; push Not at hc
  have := (lt_nN_iff hg i u _).mp hc
  have h2 := (lt_nN_iff hg i u' (nN hg i u')).not.mp (lt_irrefl _)
  linarith

include hg

lemma skip_inv (k : ℕ) (i : Fin m) (j : ℕ) (hj : j < (vst hm T0 a w S k).1 i) :
    (∃ k' < k, srv hm T0 a w S k' = i ∧ JJ hm T0 a w S k' = j) ∨
      ∃ k' < k, ep w S i j < LL hm T0 a w S k' := by
  induction k with
  | zero => simp [vst_zero] at hj
  | succ k ih =>
    by_cases hlt : j < (vst hm T0 a w S k).1 i
    · rcases ih hlt with ⟨k', hk', h⟩ | ⟨k', hk', h⟩
      · exact Or.inl ⟨k', by omega, h⟩
      · exact Or.inr ⟨k', by omega, h⟩
    · push Not at hlt
      rw [vst_succ] at hj
      by_cases hi : i = srv hm T0 a w S k
      · subst hi
        simp only [Function.update_self] at hj
        rcases Nat.lt_or_ge j (JJ hm T0 a w S k) with h1 | h1
        · right; refine ⟨k, by omega, ?_⟩
          exact (CC_spec hm hg k _).2.2 j hlt h1
        · left; exact ⟨k, by omega, rfl, by omega⟩
      · simp only [Function.update_of_ne hi] at hj; omega

lemma q_le (t : ℝ) :
    numInSystem (T0, w) a (sv hm T0 a w S) t ≤
      m + ((Finset.range (nA hg t)).filter (fun k => t < vv hm T0 a w S k)).card := by
  classical
  unfold numInSystem
  have hK : ∀ k, arrTime (T0, w) a k ≤ t ∧
      t < arrTime (T0, w) a k + delay (T0, w) a (sv hm T0 a w S) k + sv hm T0 a w S k →
      k < nA hg t := fun k hk => (lt_nA_iff hg t k).mpr hk.1
  rw [natCard_filter _ _ hK]
  set QF := (Finset.range (nA hg t)).filter (fun k => arrTime (T0, w) a k ≤ t ∧
      t < arrTime (T0, w) a k + delay (T0, w) a (sv hm T0 a w S) k + sv hm T0 a w S k)
  set WF := (Finset.range (nA hg t)).filter (fun k => t < vv hm T0 a w S k)
  set BF := (Finset.range (nA hg t)).filter (fun k => vv hm T0 a w S k ≤ t ∧
      t < vv hm T0 a w S k + sv hm T0 a w S k)
  have hsub : QF ⊆ WF ∪ BF := by
    intro k hk
    simp only [QF, Finset.mem_filter, Finset.mem_range] at hk
    have hd := delay_le hm hg k
    have he : arrTime (T0, w) a k = arr T0 a k := rfl
    rw [he] at hk
    simp only [WF, BF, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
    by_cases h : t < vv hm T0 a w S k
    · exact Or.inl ⟨hk.1, h⟩
    · push Not at h; exact Or.inr ⟨hk.1, h, by linarith⟩
  have hB : BF.card ≤ (Finset.univ.filter (fun i => w i ≤ t)).card := by
    apply Finset.card_le_card_of_injOn (srv hm T0 a w S)
    · intro k hk
      simp only [BF, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      have h1 := ep_mono hg.S_nn (w := w) (srv hm T0 a w S k) (Nat.zero_le (JJ hm T0 a w S k))
      rw [ep_zero] at h1
      have h2 : ep w S (srv hm T0 a w S k) (JJ hm T0 a w S k) = vv hm T0 a w S k := rfl
      linarith [hk.2.1]
    · intro k hk k' hk' hkk
      simp only [BF, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hk hk'
      by_contra hne
      have key : ∀ k k', k < k' → srv hm T0 a w S k = srv hm T0 a w S k' →
          vv hm T0 a w S k ≤ t ∧ t < vv hm T0 a w S k + sv hm T0 a w S k →
          vv hm T0 a w S k' ≤ t → False := by
        intro k k' hlt hs h1 h2
        have hJ := JJ_lt hm hg k k' hlt hs
        have h3 := ep_mono hg.S_nn (w := w) (srv hm T0 a w S k) (show JJ hm T0 a w S k + 1 ≤
          JJ hm T0 a w S k' by omega)
        rw [ep_JJ_succ] at h3
        have h4 : ep w S (srv hm T0 a w S k) (JJ hm T0 a w S k') = vv hm T0 a w S k' := by
          rw [hs]; rfl
        linarith [h1.2]
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact key k k' h hkk hk.2 hk'.2.1
      · exact key k' k h hkk.symm hk'.2 hk.2.1
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin m))) (fun i => t < w i)
  simp only [Finset.card_univ, Fintype.card_fin, not_lt] at hsplit
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le WF BF
  have e2 : (Finset.univ.filter fun i => t < (T0, w).2 i) = Finset.univ.filter (fun i => t < w i) :=
    rfl
  rw [e2]
  omega


lemma lindley (t : ℝ) (ht : 0 ≤ t) :
    ∃ s, 0 ≤ s ∧ s ≤ t ∧
      ((((Finset.range (nA hg t)).filter (fun k => t < vv hm T0 a w S k)).card : ℕ) : ℝ) ≤
        ((nA hg t : ℝ) - nA hg s) - ∑ i, ((nN hg i t : ℝ) - nN hg i s) := by
  classical
  set W := (Finset.range (nA hg t)).filter (fun k => t < vv hm T0 a w S k) with hW
  have harr0 : ∀ k, T0 ≤ arr T0 a k := fun k => by
    unfold arr; have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.range k) => hg.a_nn j); linarith
  by_cases hex : ∃ k, arr T0 a k ≤ t ∧ t < vv hm T0 a w S k
  swap
  · have hW0 : W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro k hk
      simp only [hW, Finset.mem_filter, Finset.mem_range] at hk
      exact hex ⟨k, (lt_nA_iff hg t k).mp hk.1, hk.2⟩
    refine ⟨t, ht, le_rfl, ?_⟩
    rw [hW0]; simp
  set ks := Nat.find hex with hksdef
  have hks := Nat.find_spec hex
  have hksmin : ∀ k < ks, ¬ (arr T0 a k ≤ t ∧ t < vv hm T0 a w S k) :=
    fun k hk => Nat.find_min hex hk
  have hks_lt : ks < nA hg t := (lt_nA_iff hg t ks).mpr hks.1
  have hWeq : W = Finset.Ico ks (nA hg t) := by
    ext k
    simp only [hW, Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hk1, hk2⟩
      refine ⟨?_, hk1⟩
      by_contra hc; push Not at hc
      exact hksmin k hc ⟨(lt_nA_iff hg t k).mp hk1, hk2⟩
    · rintro ⟨hk1, hk2⟩
      exact ⟨hk2, lt_of_lt_of_le hks.2 (vv_mono hm hg hk1)⟩
  have hP : ∃ k, k ≤ ks ∧ ∀ k', k < k' → k' ≤ ks →
      arr T0 a k' ≤ vv hm T0 a w S (k' - 1) :=
    ⟨ks, le_rfl, fun k' h1 h2 => absurd h2 (by omega)⟩
  set k0 := Nat.find hP with hk0def
  obtain ⟨hk0le, hchain⟩ := Nat.find_spec hP
  have hbreak : 0 < k0 → vv hm T0 a w S (k0 - 1) < arr T0 a k0 := by
    intro hpos; by_contra hc; push Not at hc
    have := Nat.find_min hP (show k0 - 1 < k0 by omega)
    apply this
    refine ⟨by omega, fun k' h1 h2 => ?_⟩
    rcases Nat.eq_or_lt_of_le (show k0 ≤ k' by omega) with h | h
    · rw [← h]; exact hc
    · exact hchain k' h h2
  set lo : ℝ := if k0 = 0 then 0 else vv hm T0 a w S (k0 - 1) with hlo
  have hT0 := hg.T0pos
  have hlo_lt : lo < arr T0 a k0 := by
    rw [hlo]; split_ifs with h
    · linarith [harr0 k0]
    · exact hbreak (by omega)
  have hlo_nn : 0 ≤ lo := by
    rw [hlo]; split_ifs with h
    · exact le_rfl
    · linarith [arr_le_vv hm hg (k0 - 1), harr0 (k0 - 1)]
  have hq : ∀ i, ∃ j, arr T0 a k0 ≤ ep w S i j := fun i => by
    obtain ⟨j, hj⟩ := hg.divS i (arr T0 a k0); exact ⟨j, hj.le⟩
  let q : Fin m → ℕ := fun i => Nat.find (hq i)
  let lastE : Fin m → ℝ := fun i => if q i = 0 then lo else ep w S i (q i - 1)
  have hlastE : ∀ i, lastE i < arr T0 a k0 := by
    intro i; simp only [lastE]; split_ifs with h
    · exact hlo_lt
    · have := Nat.find_min (hq i) (show q i - 1 < q i by omega); push Not at this; exact this
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set s := max lo (Finset.univ.sup' hne lastE) with hs
  have hs_lt : s < arr T0 a k0 := by
    refine max_lt hlo_lt ?_
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hne lastE
    rw [hi]; exact hlastE i
  have hs_ge : lo ≤ s := le_max_left _ _
  have hle_sup : ∀ i, lastE i ≤ s := fun i =>
    le_trans (Finset.le_sup' lastE (Finset.mem_univ i)) (le_max_right _ _)
  have claim1 : ∀ i j, s < ep w S i j → arr T0 a k0 ≤ ep w S i j := by
    intro i j hsj; by_contra hc; push Not at hc
    have hjq : j < q i := by
      by_contra hjq; push Not at hjq
      have h1 := ep_mono hg.S_nn (w := w) i hjq
      have h2 := Nat.find_spec (hq i)
      simp only [q] at h1
      linarith
    have hq0 : q i ≠ 0 := by omega
    have h1 : ep w S i j ≤ ep w S i (q i - 1) := ep_mono hg.S_nn i (by omega)
    have h2 := hle_sup i
    simp only [lastE, if_neg hq0] at h2
    linarith
  have hnAs : nA hg s = k0 := by
    apply le_antisymm
    · by_contra hc; push Not at hc
      have := (lt_nA_iff hg s k0).mp hc; linarith
    · by_contra hc; push Not at hc
      have hpos : 0 < k0 := by omega
      have h1 : ¬ (k0 - 1 < nA hg s) := by omega
      rw [lt_nA_iff] at h1
      apply h1
      have h2 : lo = vv hm T0 a w S (k0 - 1) := by rw [hlo, if_neg (by omega)]
      linarith [arr_le_vv hm hg (k0 - 1)]
  have used : ∀ i j, arr T0 a k0 ≤ ep w S i j → ep w S i j ≤ t →
      ∃ k, k0 ≤ k ∧ k < ks ∧ srv hm T0 a w S k = i ∧ JJ hm T0 a w S k = j := by
    intro i j h1 h2
    have hex1 : ∃ k, k0 ≤ k ∧ ep w S i j < vv hm T0 a w S k :=
      ⟨ks, hk0le, by linarith [hks.2]⟩
    obtain ⟨k1, ⟨hk1a, hk1b⟩, hk1min'⟩ : ∃ k1, (k0 ≤ k1 ∧ ep w S i j < vv hm T0 a w S k1) ∧
        ∀ k < k1, ¬ (k0 ≤ k ∧ ep w S i j < vv hm T0 a w S k) :=
      ⟨Nat.find hex1, Nat.find_spec hex1, fun k hk => Nat.find_min hex1 hk⟩
    have hk1min : ∀ k, k0 ≤ k → k < k1 → vv hm T0 a w S k ≤ ep w S i j := by
      intro k hk hk'
      have := hk1min' k hk'; push Not at this; exact this hk
    have hk1le : k1 ≤ ks := by
      by_contra hc; push Not at hc
      exact hk1min' ks hc ⟨hk0le, by linarith [hks.2]⟩
    have hLL : LL hm T0 a w S k1 ≤ ep w S i j := by
      unfold LL
      refine max_le ?_ ?_
      · rcases Nat.eq_or_lt_of_le hk1a with h | h
        · rw [← h]; exact h1
        · have h3 := hchain k1 h hk1le
          have h4 := hk1min (k1 - 1) (by omega) (by omega)
          linarith
      · rcases Nat.eq_zero_or_pos k1 with h | h
        · rw [h, vst_zero]; linarith [harr0 k0]
        · obtain ⟨k', hk'⟩ : ∃ k', k1 = k' + 1 := ⟨k1 - 1, by omega⟩
          rw [hk', vst_succ]
          by_cases hk0' : k0 ≤ k'
          · exact hk1min k' hk0' (by omega)
          · have e : k' = k0 - 1 := by omega
            have hpos : 0 < k0 := by omega
            rw [e]; linarith [hbreak hpos]
    by_contra hno
    push Not at hno
    have hunused : ∀ k < k1, ¬ (srv hm T0 a w S k = i ∧ JJ hm T0 a w S k = j) := by
      rintro k hk ⟨hs1, hs2⟩
      by_cases hk0 : k0 ≤ k
      · exact hno k hk0 (by omega) hs1 hs2
      · have hpos : 0 < k0 := by omega
        have h3 : vv hm T0 a w S k = ep w S i j := by rw [← hs1, ← hs2]; rfl
        have h4 := vv_mono hm hg (show k ≤ k0 - 1 by omega)
        linarith [hbreak hpos]
    have hp : (vst hm T0 a w S k1).1 i ≤ j := by
      by_contra hc; push Not at hc
      rcases skip_inv hm hg k1 i j hc with ⟨k', hk', h⟩ | ⟨k', hk', h⟩
      · exact hunused k' hk' h
      · have := LL_mono hm hg (show k' ≤ k1 by omega); linarith
    have hc : CC hm T0 a w S k1 i ≤ j := by
      by_contra hc; push Not at hc
      have := (CC_spec hm hg k1 i).2.2 j hp hc; linarith
    have h5 := ep_mono hg.S_nn (w := w) i hc
    have h6 := vv_le (T0 := T0) (a := a) (w := w) (S := S) hm k1 i
    linarith
  have hmono : ∀ i, nN hg i s ≤ nN hg i t := fun i =>
    nN_mono hg i (by linarith [arr_mono hg.a_nn (T0 := T0) hk0le, hks.1])
  have hsum : ∑ i, (nN hg i t - nN hg i s) ≤ ks - k0 := by
    set E := (Finset.univ : Finset (Fin m)).sigma (fun i => Finset.Ico (nN hg i s) (nN hg i t))
    have hcardE : E.card = ∑ i, (nN hg i t - nN hg i s) := by
      rw [Finset.card_sigma]; simp [Nat.card_Ico]
    have hsubE : E ⊆ (Finset.Ico k0 ks).image
        (fun k => (⟨srv hm T0 a w S k, JJ hm T0 a w S k⟩ : (_ : Fin m) × ℕ)) := by
      rintro ⟨i, j⟩ hij
      simp only [E, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ico] at hij
      have h1 : s < ep w S i j := by
        have := (lt_nN_iff hg i s j).not.mp (by omega); push Not at this; exact this
      have h2 : ep w S i j ≤ t := (lt_nN_iff hg i t j).mp hij.2
      obtain ⟨k, hk1, hk2, hk3, hk4⟩ := used i j (claim1 i j h1) h2
      simp only [Finset.mem_image, Finset.mem_Ico]
      exact ⟨k, ⟨hk1, hk2⟩, by rw [hk3, hk4]⟩
    have h1 := Finset.card_le_card hsubE
    have h2 := Finset.card_image_le (s := Finset.Ico k0 ks)
      (f := fun k => (⟨srv hm T0 a w S k, JJ hm T0 a w S k⟩ : (_ : Fin m) × ℕ))
    rw [Nat.card_Ico] at h2
    omega
  refine ⟨s, le_trans hlo_nn hs_ge, by linarith [hks.1, arr_mono hg.a_nn (T0 := T0) hk0le], ?_⟩
  rw [hWeq, Nat.card_Ico, hnAs]
  have e1 : (∑ i, ((nN hg i t : ℝ) - nN hg i s)) = ((∑ i, (nN hg i t - nN hg i s) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]; apply Finset.sum_congr rfl; intro i _; rw [Nat.cast_sub (hmono i)]
  rw [e1]
  have h3 : ((∑ i, (nN hg i t - nN hg i s) : ℕ) : ℝ) ≤ ((ks - k0 : ℕ) : ℝ) := by
    exact_mod_cast hsum
  rw [Nat.cast_sub hk0le] at h3
  rw [Nat.cast_sub hks_lt.le]
  linarith


theorem pathwise (t : ℝ) (ht : 0 ≤ t) :
    ∃ s, 0 ≤ s ∧ s ≤ t ∧
      (numInSystem (T0, w) a (sv hm T0 a w S) t : ℝ) - m ≤
        ((eqCount T0 a t : ℝ) - eqCount T0 a s) -
          ∑ i, ((eqCount (w i) (S i) t : ℝ) - eqCount (w i) (S i) s) := by
  obtain ⟨s, hs0, hst, hs⟩ := lindley hm hg t ht
  refine ⟨s, hs0, hst, ?_⟩
  have hq := q_le hm hg t
  have hq' : (numInSystem (T0, w) a (sv hm T0 a w S) t : ℝ) ≤ m +
      (((Finset.range (nA hg t)).filter (fun k => t < vv hm T0 a w S k)).card : ℝ) := by
    exact_mod_cast hq
  simp only [eqCount_A hg, eqCount_N hg]
  linarith

end lindley

section hist
variable (hm : 0 < m) {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S S' : Fin m → ℕ → ℝ}

/-- `S'` agrees with `S` except possibly at slot `(i0, j0)` -/
def AgreeExcept (S S' : Fin m → ℕ → ℝ) (i0 : Fin m) (j0 : ℕ) : Prop :=
  ∀ i j, (i, j) ≠ (i0, j0) → S' i j = S i j

lemma ep_agree {i0 : Fin m} {j0 : ℕ} (h : AgreeExcept S S' i0 j0) (i : Fin m) (j : ℕ)
    (hj : i ≠ i0 ∨ j ≤ j0) : ep w S' i j = ep w S i j := by
  unfold ep; congr 1; apply Finset.sum_congr rfl; intro l hl
  apply h; intro he
  simp only [Prod.mk.injEq] at he
  simp only [Finset.mem_range] at hl
  rcases hj with hj | hj
  · exact hj he.1
  · omega

lemma cand_congr (hdiv : ∀ i (x : ℝ), ∃ j, x < ep w S i j) (hS : ∀ i j, 0 ≤ S i j)
    (p : Fin m → ℕ) (L : ℝ) (i : Fin m)
    (hag : ∀ j ≤ cand w S p L i, ep w S' i j = ep w S i j) :
    cand w S' p L i = cand w S p L i := by
  classical
  obtain ⟨h1, h2, h3⟩ := cand_spec hS hdiv p L i
  have hex' : ∃ j, p i ≤ j ∧ L ≤ ep w S' i j := ⟨_, h1, by rw [hag _ le_rfl]; exact h2⟩
  have e' : cand w S' p L i = Nat.find hex' := by unfold cand; rw [dif_pos hex']
  rw [e']
  apply le_antisymm
  · exact Nat.find_min' hex' ⟨h1, by rw [hag _ le_rfl]; exact h2⟩
  · by_contra hc
    push Not at hc
    have hs := Nat.find_spec hex'
    have := h3 _ hs.1 hc
    rw [← hag _ hc.le] at this
    linarith [hs.2]

variable (hg : Good T0 a w S)
include hg

lemma hist {i0 : Fin m} {j0 : ℕ} (h : AgreeExcept S S' i0 j0) (K : ℕ)
    (hK : srv hm T0 a w S K = i0 ∧ JJ hm T0 a w S K = j0) :
    ∀ l ≤ K, vst hm T0 a w S' l = vst hm T0 a w S l ∧ CC hm T0 a w S' l = CC hm T0 a w S l ∧
      srv hm T0 a w S' l = srv hm T0 a w S l ∧ JJ hm T0 a w S' l = JJ hm T0 a w S l ∧
      vv hm T0 a w S' l = vv hm T0 a w S l := by
  -- CC at l on server i0 is ≤ j0
  have hCC : ∀ l ≤ K, CC hm T0 a w S l i0 ≤ j0 := by
    intro l hl
    have := CC_mono hm hg i0 hl
    simp only at this
    rw [← hK.2, ← hK.1]
    unfold JJ; rw [hK.1]; exact this
  have step : ∀ l ≤ K, vst hm T0 a w S' l = vst hm T0 a w S l →
      CC hm T0 a w S' l = CC hm T0 a w S l ∧
      srv hm T0 a w S' l = srv hm T0 a w S l ∧ JJ hm T0 a w S' l = JJ hm T0 a w S l ∧
      vv hm T0 a w S' l = vv hm T0 a w S l := by
    intro l hl hv
    have hLL : LL hm T0 a w S' l = LL hm T0 a w S l := by unfold LL; rw [hv]
    have hC : CC hm T0 a w S' l = CC hm T0 a w S l := by
      funext i
      unfold CC; rw [hv, hLL]
      apply cand_congr hg.divS hg.S_nn
      intro j hj
      apply ep_agree h
      by_cases hi : i = i0
      · right; subst hi
        exact le_trans hj (hCC l hl)
      · left; exact hi
    have hf : (fun i => ep w S' i (CC hm T0 a w S' l i)) = (fun i => ep w S i (CC hm T0 a w S l i)) := by
      funext i; rw [hC]
      apply ep_agree h
      by_cases hi : i = i0
      · right; subst hi; exact hCC l hl
      · left; exact hi
    have hsrv : srv hm T0 a w S' l = srv hm T0 a w S l := by unfold srv; rw [hf]
    have hJ : JJ hm T0 a w S' l = JJ hm T0 a w S l := by unfold JJ; rw [hsrv, hC]
    refine ⟨hC, hsrv, hJ, ?_⟩
    unfold vv; rw [hsrv, hJ]
    apply ep_agree h
    by_cases hi : srv hm T0 a w S l = i0
    · right; unfold JJ; rw [hi]; exact hCC l hl
    · left; exact hi
  have hv : ∀ l ≤ K, vst hm T0 a w S' l = vst hm T0 a w S l := by
    intro l
    induction l with
    | zero => intro _; rfl
    | succ l ih =>
      intro hl
      have h1 := ih (by omega)
      obtain ⟨_, h3, h4, h5⟩ := step l (by omega) h1
      rw [vst_succ, vst_succ, h1, h3, h4, h5]
  intro l hl
  exact ⟨hv l hl, step l hl (hv l hl)⟩

lemma sv_agree {i0 : Fin m} {j0 : ℕ} (h : AgreeExcept S S' i0 j0) (K : ℕ)
    (hK : srv hm T0 a w S K = i0 ∧ JJ hm T0 a w S K = j0) (l : ℕ) (hl : l < K) :
    sv hm T0 a w S' l = sv hm T0 a w S l := by
  obtain ⟨_, _, h3, h4, _⟩ := hist hm hg h K hK l hl.le
  unfold sv; rw [h3, h4]
  apply h
  intro he
  simp only [Prod.mk.injEq] at he
  have := JJ_lt hm hg l K hl (by rw [he.1, hK.1])
  omega

end hist

section meas
variable {Ω : Type*} [MeasurableSpace Ω]

lemma meas_comp_nat {β : Type*} [MeasurableSpace β] {g : ℕ → Ω → β} (hg : ∀ n, Measurable (g n))
    {c : Ω → ℕ} (hc : Measurable c) : Measurable (fun ω => g (c ω) ω) := by
  have h : Measurable (fun q : Ω × ℕ => g q.2 q.1) :=
    measurable_from_prod_countable_left fun n => hg n
  exact h.comp (measurable_id.prodMk hc)

lemma meas_comp_fin {β : Type*} [MeasurableSpace β] {g : Fin m → Ω → β} (hg : ∀ n, Measurable (g n))
    {c : Ω → Fin m} (hc : Measurable c) : Measurable (fun ω => g (c ω) ω) := by
  have h : Measurable (fun q : Ω × Fin m => g q.2 q.1) :=
    measurable_from_prod_countable_left fun n => hg n
  exact h.comp (measurable_id.prodMk hc)

lemma amin_eq_iff (hm : 0 < m) (f : Fin m → ℝ) (i0 : Fin m) :
    amin hm f = i0 ↔ (∀ i', f i0 ≤ f i') ∧ ∀ i < i0, ¬ ∀ i', f i ≤ f i' := by
  obtain ⟨h1, h2⟩ := amin_spec hm f
  constructor
  · rintro rfl
    exact ⟨h1, fun i hi hmin => absurd (h2 i hmin) (not_le.mpr hi)⟩
  · rintro ⟨g1, g2⟩
    apply le_antisymm (h2 i0 g1)
    by_contra hc; push Not at hc
    exact g2 _ hc h1

lemma measurable_amin (hm : 0 < m) {f : Ω → Fin m → ℝ} (hf : ∀ i, Measurable (fun ω => f ω i)) :
    Measurable (fun ω => amin hm (f ω)) := by
  apply measurable_to_countable'
  intro i0
  have : (fun ω => amin hm (f ω)) ⁻¹' {i0} =
      (⋂ i', {ω | f ω i0 ≤ f ω i'}) ∩ ⋂ i ∈ Finset.univ.filter (· < i0), (⋂ i', {ω | f ω i ≤ f ω i'})ᶜ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, amin_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff]
  rw [this]
  exact (MeasurableSet.iInter fun i' => measurableSet_le (hf i0) (hf i')).inter
    (Finset.measurableSet_biInter _ fun i _ =>
      (MeasurableSet.iInter fun i' => measurableSet_le (hf i) (hf i')).compl)

variable (hm : 0 < m) {T0 : Ω → ℝ} {a : ℕ → Ω → ℝ} {w : Fin m → Ω → ℝ} {S : Fin m → ℕ → Ω → ℝ}
  (hT0 : Measurable T0) (ha : ∀ k, Measurable (a k)) (hw : ∀ i, Measurable (w i))
  (hS : ∀ i j, Measurable (S i j))

local notation "Aω" ω => (fun k => a k ω)
local notation "Wω" ω => (fun i => w i ω)
local notation "Sω" ω => (fun i j => S i j ω)

include hw hS in
lemma measurable_ep (i : Fin m) (j : ℕ) : Measurable (fun ω => ep (Wω ω) (Sω ω) i j) :=
  (hw i).add (Finset.measurable_sum _ fun l _ => hS i l)

include hT0 ha in
lemma measurable_arr (k : ℕ) : Measurable (fun ω => arr (T0 ω) (Aω ω) k) :=
  hT0.add (Finset.measurable_sum _ fun l _ => ha l)

include hw hS in
lemma measurable_cand {p : Ω → Fin m → ℕ} (hp : ∀ i, Measurable (fun ω => p ω i)) {L : Ω → ℝ}
    (hL : Measurable L) (i : Fin m) :
    Measurable (fun ω => cand (Wω ω) (Sω ω) (p ω) (L ω) i) := by
  classical
  apply measurable_to_countable'
  intro n
  set E : ℕ → Set Ω := fun j => {ω | p ω i ≤ j ∧ L ω ≤ ep (Wω ω) (Sω ω) i j} with hE
  have hEm : ∀ j, MeasurableSet (E j) := fun j =>
    (measurableSet_le (hp i) measurable_const).inter (measurableSet_le hL (measurable_ep hw hS i j))
  have : (fun ω => cand (Wω ω) (Sω ω) (p ω) (L ω) i) ⁻¹' {n} =
      (E n ∩ ⋂ j ∈ Finset.range n, (E j)ᶜ) ∪ ((⋂ j, (E j)ᶜ) ∩ {ω | p ω i = n}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_range, hE, Set.mem_ofPred_eq]
    unfold cand
    split_ifs with h
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, fun j hj => h2 j hj⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
        · exact ⟨h1, fun j hj => h2 j hj⟩
        · obtain ⟨j, hj⟩ := h; exact absurd hj (h1 j)
    · constructor
      · intro h1; right; exact ⟨fun j hj => h ⟨j, hj⟩, h1⟩
      · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
        · exact absurd ⟨n, h1⟩ h
        · exact h2
  rw [this]
  refine ((hEm n).inter (Finset.measurableSet_biInter _ fun j _ => (hEm j).compl)).union
    ((MeasurableSet.iInter fun j => (hEm j).compl).inter ?_)
  exact (measurableSet_eq_fun (hp i) measurable_const)

include hT0 ha hw hS in
theorem measurable_vst (k : ℕ) :
    Measurable (fun ω => vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) ∧
    (∀ i, Measurable (fun ω => CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i)) ∧
    Measurable (fun ω => srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) ∧
    Measurable (fun ω => JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) ∧
    Measurable (fun ω => vv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) := by
  have rest : ∀ k, Measurable (fun ω => vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) →
      (∀ i, Measurable (fun ω => CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i)) ∧
      Measurable (fun ω => srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) ∧
      Measurable (fun ω => JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) ∧
      Measurable (fun ω => vv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) := by
    intro k hv
    have hp : ∀ i, Measurable (fun ω => (vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k).1 i) := fun i =>
      (measurable_pi_apply i).comp (measurable_fst.comp hv)
    have hL : Measurable (fun ω => LL hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) :=
      (measurable_arr hT0 ha k).max (measurable_snd.comp hv)
    have hC : ∀ i, Measurable (fun ω => CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i) := fun i =>
      measurable_cand hw hS hp hL i
    have hepC : ∀ i, Measurable (fun ω => ep (Wω ω) (Sω ω) i (CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i)) :=
      fun i => meas_comp_nat (g := fun n ω => ep (Wω ω) (Sω ω) i n) (fun n => measurable_ep hw hS i n) (hC i)
    have hsrv : Measurable (fun ω => srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) :=
      measurable_amin hm (f := fun ω i => ep (Wω ω) (Sω ω) i (CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i)) hepC
    have hJ : Measurable (fun ω => JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) :=
      meas_comp_fin (g := fun i ω => CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i) hC hsrv
    refine ⟨hC, hsrv, hJ, ?_⟩
    exact meas_comp_fin (g := fun i ω => ep (Wω ω) (Sω ω) i (CC hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k i))
      hepC hsrv
  have hv : ∀ k, Measurable (fun ω => vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) := by
    intro k
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      obtain ⟨_, hsrv, hJ, hvv⟩ := rest k ih
      have e : (fun ω => vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) (k + 1)) = fun ω =>
          (Function.update (vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k).1
            (srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) (JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k + 1),
           vv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) := by
        funext ω; exact vst_succ _ _ _ _ _ k
      rw [e]
      refine Measurable.prodMk ?_ hvv
      rw [measurable_pi_iff]; intro i
      have hset : MeasurableSet {ω | srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k = i} :=
        hsrv (measurableSet_singleton i)
      have e2 : (fun ω => Function.update (vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k).1
            (srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) (JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k + 1) i) =
          fun ω => if srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k = i then
            JJ hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k + 1 else (vst hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k).1 i := by
        funext ω
        by_cases h : srv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k = i
        · rw [if_pos h, ← h, Function.update_self]
        · rw [if_neg h, Function.update_of_ne (Ne.symm h)]
      rw [e2]
      exact Measurable.ite hset (hJ.add_const 1) ((measurable_pi_apply i).comp (measurable_fst.comp ih))
  exact ⟨hv k, rest k (hv k)⟩

include hT0 ha hw hS in
lemma measurable_sv (k : ℕ) : Measurable (fun ω => sv hm (T0 ω) (Aω ω) (Wω ω) (Sω ω) k) := by
  obtain ⟨_, _, hsrv, hJ, _⟩ := measurable_vst hm hT0 ha hw hS k
  have h1 : Measurable (fun q : Ω × (Fin m × ℕ) => S q.2.1 q.2.2 q.1) :=
    measurable_from_prod_countable_left fun p => hS p.1 p.2
  exact h1.comp (measurable_id.prodMk (hsrv.prodMk hJ))

end meas

end Coup
end GIGnBounds.Tail

namespace IndUp

lemma indep_update {J : Type*} [Countable J] [DecidableEq J] (ν : J → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (j0 : J) (E : Set (J → ℝ)) (hE : MeasurableSet E)
    (Gd : Set (J → ℝ)) (hGd : ∀ᵐ z ∂(Measure.infinitePi ν), z ∈ Gd)
    (Y : Set ℝ) (hY : ν j0 Yᶜ = 0) (c : ℝ)
    (hinv : ∀ z ∈ Gd, z j0 ∈ Y → (z ∈ E ↔ Function.update z j0 c ∈ E))
    (C : Set ℝ) (hC : MeasurableSet C) :
    Measure.infinitePi ν (E ∩ {z | z j0 ∈ C}) = Measure.infinitePi ν E * ν j0 C := by
  set P := Measure.infinitePi ν
  set U : (J → ℝ) → (J → ℝ) := fun z => Function.update z j0 c with hU
  have hUm : Measurable U := by
    rw [measurable_pi_iff]; intro j
    by_cases h : j = j0
    · subst h; simp only [hU, Function.update_self]; exact measurable_const
    · simp only [hU, Function.update_of_ne h]; exact measurable_pi_apply j
  set E' := U ⁻¹' E
  have hY' : ∀ᵐ z ∂P, z j0 ∈ Y := by
    have : ∀ᵐ y ∂(ν j0), y ∈ Y := by
      rw [ae_iff]; exact hY
    exact (measurePreserving_eval_infinitePi ν j0).quasiMeasurePreserving.ae this
  have hEE : E =ᵐ[P] E' := by
    filter_upwards [hGd, hY'] with z h1 h2
    exact propext (hinv z h1 h2)
  -- independence
  set mm : J → MeasurableSpace (J → ℝ) := fun j => (inferInstance : MeasurableSpace ℝ).comap (fun z => z j)
  have hind : iIndepFun (fun (j : J) (z : J → ℝ) => z j) P :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have hiInd : iIndep mm P := (iIndepFun_iff_iIndep _ _ _).mp hind
  have h_le : ∀ j, mm j ≤ (inferInstance : MeasurableSpace (J → ℝ)) := fun j =>
    (measurable_pi_apply j).comap_le
  have hdis : Disjoint ({j0} : Set J) {j0}ᶜ := disjoint_compl_right
  have hI := indep_iSup_of_disjoint h_le hiInd hdis
  have hUm' : Measurable[⨆ j ∈ ({j0}ᶜ : Set J), mm j] U := by
    rw [@measurable_pi_iff]; intro j
    by_cases h : j = j0
    · subst h; simp only [hU, Function.update_self]; exact measurable_const
    · simp only [hU, Function.update_of_ne h]
      exact Measurable.mono (comap_measurable (fun z : J → ℝ => z j))
        (le_iSup₂ (f := fun j (_ : j ∈ ({j0}ᶜ : Set J)) => mm j) j h) le_rfl
  have hE'm : MeasurableSet[⨆ j ∈ ({j0}ᶜ : Set J), mm j] E' := hUm' hE
  have hCm : MeasurableSet[⨆ j ∈ ({j0} : Set J), mm j] {z : J → ℝ | z j0 ∈ C} := by
    have : Measurable[⨆ j ∈ ({j0} : Set J), mm j] (fun z : J → ℝ => z j0) :=
      Measurable.mono (comap_measurable (fun z : J → ℝ => z j0))
        (le_iSup₂ (f := fun j (_ : j ∈ ({j0} : Set J)) => mm j) j0 rfl) le_rfl
    exact this hC
  have hprod := (Indep_iff _ _ P).mp hI _ _ hCm hE'm
  have hPC : P {z : J → ℝ | z j0 ∈ C} = ν j0 C := by
    rw [← Measure.infinitePi_map_eval ν j0, Measure.map_apply (measurable_pi_apply j0) hC]; rfl
  calc P (E ∩ {z | z j0 ∈ C}) = P (E' ∩ {z | z j0 ∈ C}) :=
        measure_congr (hEE.inter (ae_eq_refl _))
    _ = P ({z : J → ℝ | z j0 ∈ C} ∩ E') := by rw [Set.inter_comm]
    _ = P {z : J → ℝ | z j0 ∈ C} * P E' := hprod
    _ = P E * ν j0 C := by rw [hPC, ← measure_congr hEE, mul_comm]

end IndUp


namespace GIGnBounds.Tail
namespace LawAux
open Coup

variable {m : ℕ}

abbrev I' (m : ℕ) := Option ℕ ⊕ (Fin m × Option ℕ)

def T0z (z : I' m → ℝ) : ℝ := z (Sum.inl none)
def az (z : I' m → ℝ) : ℕ → ℝ := fun k => z (Sum.inl (some k))
def wz (z : I' m → ℝ) : Fin m → ℝ := fun i => z (Sum.inr (i, none))
def Sz (z : I' m → ℝ) : Fin m → ℕ → ℝ := fun i j => z (Sum.inr (i, some j))

lemma Good_update {T0 : ℝ} {a : ℕ → ℝ} {w : Fin m → ℝ} {S S' : Fin m → ℕ → ℝ} {i0 : Fin m} {j0 : ℕ}
    (hg : Good T0 a w S) (h : AgreeExcept S S' i0 j0) (hy : 0 ≤ S' i0 j0) : Good T0 a w S' := by
  classical
  have hS' : ∀ i j, 0 ≤ S' i j := by
    intro i j
    by_cases hij : (i, j) = (i0, j0)
    · simp only [Prod.mk.injEq] at hij; rw [hij.1, hij.2]; exact hy
    · rw [h i j hij]; exact hg.S_nn i j
  refine ⟨hg.T0pos, hg.a_nn, hg.w_pos, hS', fun i x => ?_, hg.divA⟩
  obtain ⟨j, hj⟩ := hg.divS i (x + S i0 j0)
  refine ⟨j, ?_⟩
  have hterm : ∀ l, S i l - (if i = i0 ∧ l = j0 then S i0 j0 else 0) ≤ S' i l := by
    intro l
    by_cases hc : i = i0 ∧ l = j0
    · rw [if_pos hc, hc.1, hc.2]; linarith [hS' i0 j0]
    · rw [if_neg hc, h i l (by simp only [ne_eq, Prod.mk.injEq]; exact hc)]; linarith
  have hsum : ∑ l ∈ Finset.range j, (if i = i0 ∧ l = j0 then S i0 j0 else 0) ≤ S i0 j0 := by
    by_cases hi : i = i0
    · simp only [hi, true_and]
      rw [Finset.sum_ite_eq' (Finset.range j) j0 (fun _ => S i0 j0)]
      split_ifs
      · exact le_rfl
      · exact hg.S_nn _ _
    · simp [hi]; exact hg.S_nn _ _
  have h2 := Finset.sum_le_sum (fun l (_ : l ∈ Finset.range j) => hterm l)
  rw [Finset.sum_sub_distrib] at h2
  unfold ep at hj ⊢
  linarith

section prob
variable {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]

local notation "PP" => Measure.infinitePi (RevAux.nuJ m μA μS)

lemma coord_indep : iIndepFun (fun (k : I' m) (z : I' m → ℝ) => z k) (Measure.infinitePi (RevAux.nuJ m μA μS)) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

lemma ae_good (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) :
    ∀ᵐ z ∂(Measure.infinitePi (RevAux.nuJ m μA μS)), Good (T0z z) (az z) (wz z) (Sz z) := by
  have hA' := RevAux.good_single hA (fun (o : Option ℕ) (z : I' m → ℝ) => z (Sum.inl o))
    (fun o => measurable_pi_apply _) ((coord_indep (μA := μA) (μS := μS)).precomp Sum.inl_injective)
    (by rw [Measure.infinitePi_map_eval]; rfl) (fun j => by rw [Measure.infinitePi_map_eval]; rfl)
  have hS' : ∀ i : Fin m, ∀ᵐ z ∂(Measure.infinitePi (RevAux.nuJ m μA μS)),
      0 < z (Sum.inr (i, none)) ∧ (∀ j, 0 ≤ z (Sum.inr (i, some j))) ∧
        ∀ t : ℝ, ∃ K, t < ∑ j ∈ Finset.range K, z (Sum.inr (i, some j)) := fun i =>
    RevAux.good_single hS (fun (o : Option ℕ) (z : I' m → ℝ) => z (Sum.inr (i, o)))
      (fun o => measurable_pi_apply _)
      ((coord_indep (μA := μA) (μS := μS)).precomp (g := fun o : Option ℕ => (Sum.inr (i, o) : I' m))
        (fun o o' h => by simpa using h))
      (by rw [Measure.infinitePi_map_eval]; rfl) (fun j => by rw [Measure.infinitePi_map_eval]; rfl)
  filter_upwards [hA', ae_all_iff.mpr hS'] with z h1 h2
  refine ⟨h1.1, fun k => h1.2.1 k, fun i => (h2 i).1, fun i j => (h2 i).2.1 j, fun i x => ?_, fun x => ?_⟩
  · obtain ⟨K, hK⟩ := (h2 i).2.2 x
    refine ⟨K, ?_⟩
    unfold ep wz Sz; linarith [(h2 i).1]
  · obtain ⟨K, hK⟩ := h1.2.2 x
    refine ⟨K, ?_⟩
    unfold arr T0z az; linarith [h1.1]

variable (hm : 0 < m)

noncomputable def svz (z : I' m → ℝ) (k : ℕ) : ℝ := sv hm (T0z z) (az z) (wz z) (Sz z) k
noncomputable def srvz (z : I' m → ℝ) (k : ℕ) : Fin m := srv hm (T0z z) (az z) (wz z) (Sz z) k
noncomputable def JJz (z : I' m → ℝ) (k : ℕ) : ℕ := JJ hm (T0z z) (az z) (wz z) (Sz z) k

lemma meas_all (k : ℕ) : Measurable (fun z : I' m → ℝ => svz hm z k) ∧
    Measurable (fun z : I' m → ℝ => srvz hm z k) ∧ Measurable (fun z : I' m → ℝ => JJz hm z k) := by
  have hT : Measurable (fun z : I' m → ℝ => T0z z) := measurable_pi_apply _
  have ha : ∀ k, Measurable (fun z : I' m → ℝ => az z k) := fun k => measurable_pi_apply _
  have hw : ∀ i, Measurable (fun z : I' m → ℝ => wz z i) := fun i => measurable_pi_apply _
  have hS : ∀ i j, Measurable (fun z : I' m → ℝ => Sz z i j) := fun i j => measurable_pi_apply _
  obtain ⟨_, _, h3, h4, _⟩ := measurable_vst hm hT ha hw hS k
  exact ⟨measurable_sv hm hT ha hw hS k, h3, h4⟩

lemma upd_T0 (z : I' m → ℝ) (i : Fin m) (j : ℕ) (y : ℝ) :
    T0z (Function.update z (Sum.inr (i, some j)) y) = T0z z := by
  unfold T0z; rw [Function.update_of_ne (by simp)]
lemma upd_a (z : I' m → ℝ) (i : Fin m) (j : ℕ) (y : ℝ) :
    az (Function.update z (Sum.inr (i, some j)) y) = az z := by
  funext k; unfold az; rw [Function.update_of_ne (by simp)]
lemma upd_w (z : I' m → ℝ) (i : Fin m) (j : ℕ) (y : ℝ) :
    wz (Function.update z (Sum.inr (i, some j)) y) = wz z := by
  funext k; unfold wz; rw [Function.update_of_ne (by simp)]
lemma upd_S (z : I' m → ℝ) (i : Fin m) (j : ℕ) (y : ℝ) :
    AgreeExcept (Sz z) (Sz (Function.update z (Sum.inr (i, some j)) y)) i j := by
  intro i' j' h
  unfold Sz; rw [Function.update_of_ne]
  intro he; apply h; simp only [Sum.inr.injEq, Prod.mk.injEq, Option.some.injEq] at he
  rw [he.1, he.2]
lemma upd_S_val (z : I' m → ℝ) (i : Fin m) (j : ℕ) (y : ℝ) :
    Sz (Function.update z (Sum.inr (i, some j)) y) i j = y := by
  unfold Sz; simp
lemma agree_symm {S S' : Fin m → ℕ → ℝ} {i j} (h : AgreeExcept S S' i j) : AgreeExcept S' S i j :=
  fun i' j' hne => (h i' j' hne).symm

/-- the event for the induction step -/
def Aev (E : Set (I' m → ℝ)) (C : ℕ → Set ℝ) (K : ℕ) (i : Fin m) (j : ℕ) : Set (I' m → ℝ) :=
  E ∩ {z | ∀ l < K, svz hm z l ∈ C l} ∩ {z | srvz hm z K = i ∧ JJz hm z K = j}

lemma Aev_inv_one (E : Set (I' m → ℝ))
    (hEinv : ∀ z (i : Fin m) (j : ℕ) y, z ∈ E ↔ Function.update z (Sum.inr (i, some j)) y ∈ E)
    (C : ℕ → Set ℝ) (K : ℕ) (i : Fin m) (j : ℕ) (z z' : I' m → ℝ)
    (hz : Good (T0z z) (az z) (wz z) (Sz z))
    (hT : T0z z' = T0z z) (ha : az z' = az z) (hw : wz z' = wz z) (hS : AgreeExcept (Sz z) (Sz z') i j)
    (hE' : z ∈ E ↔ z' ∈ E) (h : z ∈ Aev hm E C K i j) : z' ∈ Aev hm E C K i j := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have hK : srv hm (T0z z) (az z) (wz z) (Sz z) K = i ∧ JJ hm (T0z z) (az z) (wz z) (Sz z) K = j :=
    ⟨h3, h4⟩
  obtain ⟨_, _, e3, e4, _⟩ := hist hm hz hS K hK K le_rfl
  refine ⟨⟨hE'.mp h1, fun l hl => ?_⟩, ?_, ?_⟩
  · have := sv_agree hm hz hS K hK l hl
    unfold svz at h2 ⊢
    rw [hT, ha, hw, this]; exact h2 l hl
  · unfold srvz; rw [hT, ha, hw, e3]; exact h3
  · unfold JJz; rw [hT, ha, hw, e4]; exact h4

theorem Rprime (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) (E : Set (I' m → ℝ)) (hEm : MeasurableSet E)
    (hEinv : ∀ z (i : Fin m) (j : ℕ) y, z ∈ E ↔ Function.update z (Sum.inr (i, some j)) y ∈ E)
    (C : ℕ → Set ℝ) (hC : ∀ l, MeasurableSet (C l)) (K : ℕ) :
    Measure.infinitePi (RevAux.nuJ m μA μS) (E ∩ {z | ∀ l < K, svz hm z l ∈ C l}) =
      Measure.infinitePi (RevAux.nuJ m μA μS) E * ∏ l ∈ Finset.range K, μS (C l) := by
  classical
  set P := Measure.infinitePi (RevAux.nuJ m μA μS)
  have hBm : ∀ K, MeasurableSet {z : I' m → ℝ | ∀ l < K, svz hm z l ∈ C l} := by
    intro K
    have : {z : I' m → ℝ | ∀ l < K, svz hm z l ∈ C l} = ⋂ l ∈ Finset.range K, (fun z => svz hm z l) ⁻¹' C l := by
      ext z; simp
    rw [this]
    exact Finset.measurableSet_biInter _ fun l _ => (meas_all hm l).1 (hC l)
  have hAm : ∀ K (i : Fin m) j, MeasurableSet (Aev hm E C K i j) := by
    intro K i j
    refine (hEm.inter (hBm K)).inter ?_
    have : {z : I' m → ℝ | srvz hm z K = i ∧ JJz hm z K = j} =
        (fun z => srvz hm z K) ⁻¹' {i} ∩ (fun z => JJz hm z K) ⁻¹' {j} := by ext z; simp
    rw [this]
    exact ((meas_all hm K).2.1 (measurableSet_singleton i)).inter
      ((meas_all hm K).2.2 (measurableSet_singleton j))
  have hdisj : ∀ K (D : Fin m × ℕ → Set (I' m → ℝ)), (∀ p, D p ⊆ Aev hm E C K p.1 p.2) →
      Pairwise (Function.onFun Disjoint D) := by
    intro K D hD p q hpq
    rw [Function.onFun, Set.disjoint_left]
    intro z hp hq
    obtain ⟨_, hp1, hp2⟩ := hD p hp
    obtain ⟨_, hq1, hq2⟩ := hD q hq
    exact hpq (Prod.ext (hp1.symm.trans hq1) (hp2.symm.trans hq2))
  have hpart : ∀ K, E ∩ {z | ∀ l < K, svz hm z l ∈ C l} = ⋃ p : Fin m × ℕ, Aev hm E C K p.1 p.2 := by
    intro K; ext z
    simp only [Aev, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨h1, h2⟩, rfl, rfl⟩
    · rintro ⟨i, j, ⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
  induction K with
  | zero => simp
  | succ K ih =>
    have hsplit : E ∩ {z | ∀ l < K + 1, svz hm z l ∈ C l} =
        ⋃ p : Fin m × ℕ, (Aev hm E C K p.1 p.2 ∩ {z | z (Sum.inr (p.1, some p.2)) ∈ C K}) := by
      ext z
      simp only [Aev, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Prod.exists]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨srvz hm z K, JJz hm z K, ⟨⟨h1, fun l hl => h2 l (by omega)⟩, rfl, rfl⟩, ?_⟩
        exact h2 K (by omega)
      · rintro ⟨i, j, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩
        refine ⟨h1, fun l hl => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · exact h2 l hl
        · have : svz hm z l = z (Sum.inr (i, some j)) := by
            unfold svz sv; rw [← h3, ← h4]; rfl
          rw [this]; exact h5
    have hterm : ∀ p : Fin m × ℕ, P (Aev hm E C K p.1 p.2 ∩ {z | z (Sum.inr (p.1, some p.2)) ∈ C K}) =
        P (Aev hm E C K p.1 p.2) * μS (C K) := by
      rintro ⟨i, j⟩
      have hY : RevAux.nuJ m μA μS (Sum.inr (i, some j)) (Set.Ici 0)ᶜ = 0 := by
        rw [Set.compl_Ici]; exact hS.nonneg
      refine IndUp.indep_update (RevAux.nuJ m μA μS) (Sum.inr (i, some j)) _ (hAm K i j)
        {z | Good (T0z z) (az z) (wz z) (Sz z)} (ae_good hA hS) (Set.Ici 0) hY 0 ?_ (C K) (hC K)
      intro z hz hz0
      have hg' : Good (T0z (Function.update z (Sum.inr (i, some j)) 0))
          (az (Function.update z (Sum.inr (i, some j)) 0)) (wz (Function.update z (Sum.inr (i, some j)) 0))
          (Sz (Function.update z (Sum.inr (i, some j)) 0)) := by
        rw [upd_T0, upd_a, upd_w]
        exact Good_update hz (upd_S z i j 0) (by rw [upd_S_val])
      constructor
      · exact Aev_inv_one hm E hEinv C K i j z _ hz (upd_T0 z i j 0) (upd_a z i j 0) (upd_w z i j 0)
          (upd_S z i j 0) (hEinv z i j 0)
      · exact Aev_inv_one hm E hEinv C K i j _ z hg' (upd_T0 z i j 0).symm (upd_a z i j 0).symm
          (upd_w z i j 0).symm (agree_symm (upd_S z i j 0)) (hEinv z i j 0).symm
    rw [hsplit, measure_iUnion (hdisj K _ (fun p => Set.inter_subset_left))
      (fun p => (hAm K p.1 p.2).inter (show MeasurableSet {z : I' m → ℝ | z (Sum.inr (p.1, some p.2)) ∈ C K}
        from measurable_pi_apply _ (hC K)))]
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_right, ← measure_iUnion (hdisj K _ (fun p => le_rfl)) (fun p => hAm K p.1 p.2),
      ← hpart K, ih, Finset.prod_range_succ, mul_assoc]

end prob

section qmeas

lemma measurable_sortVec {n : ℕ} : Measurable (sortVec : (Fin n → ℝ) → (Fin n → ℝ)) := by
  classical
  letI : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤
  haveI : MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hsort : Measurable (fun v : Fin n → ℝ => Tuple.sort v) := by
    apply measurable_to_countable'
    intro σ
    have : (fun v : Fin n → ℝ => Tuple.sort v) ⁻¹' {σ} =
        ⋂ i, ⋂ j, (({v : Fin n → ℝ | ¬ i ≤ j} ∪ {v | v (σ i) ≤ v (σ j)}) ∩
          ({v : Fin n → ℝ | ¬ i < j} ∪ {v | v (σ i) ≠ v (σ j)} ∪ {v | σ i < σ j})) := by
      ext v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_union, Set.mem_ofPred_eq]
      rw [eq_comm, Tuple.eq_sort_iff]
      constructor
      · rintro ⟨h1, h2⟩ i j
        refine ⟨?_, ?_⟩
        · by_cases hij : i ≤ j
          · right; exact h1 hij
          · left; exact hij
        · by_cases hij : i < j
          · by_cases he : v (σ i) = v (σ j)
            · right; exact h2 i j hij he
            · left; right; exact he
          · left; left; exact hij
      · intro h
        refine ⟨fun i j hij => ?_, fun i j hij he => ?_⟩
        · rcases (h i j).1 with h' | h'
          · exact absurd hij h'
          · exact h'
        · rcases (h i j).2 with (h' | h') | h'
          · exact absurd hij h'
          · exact absurd he h'
          · exact h'
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    refine ((MeasurableSet.const _).union ?_).inter
      (((MeasurableSet.const _).union ?_).union (MeasurableSet.const _))
    · exact measurableSet_le (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))
    · exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
  show Measurable (fun v : Fin n → ℝ => fun j => v (Tuple.sort v j))
  refine measurable_pi_lambda _ fun j => ?_
  have h1 : Measurable (fun q : (Fin n → ℝ) × Equiv.Perm (Fin n) => q.1 (q.2 j)) :=
    measurable_from_prod_countable_left fun σ => measurable_pi_apply (σ j)
  exact h1.comp (measurable_id.prodMk hsort)

lemma measurable_work (k : ℕ) :
    Measurable (fun q : QueueSpace m => work q.1 (fun j => (q.2 j).1) (fun j => (q.2 j).2) k) := by
  induction k with
  | zero =>
    simp only [work]
    refine (measurable_sortVec (n := m)).comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    fun_prop
  | succ k ih =>
    simp only [work]
    refine (measurable_sortVec (n := m)).comp ?_
    refine measurable_pi_lambda _ fun i => ?_
    have hs : Measurable (fun q : QueueSpace m => (q.2 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
    have ha : Measurable (fun q : QueueSpace m => (q.2 k).1) :=
      measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd)
    have hite : Measurable (fun q : QueueSpace m => if (i : ℕ) = 0 then (q.2 k).2 else 0) := by
      by_cases h : (i : ℕ) = 0
      · simp only [h, if_true]; exact hs
      · simp only [h, if_false]; exact measurable_const
    exact ((((measurable_pi_apply i).comp ih).add hite).sub ha).max measurable_const

lemma measurable_queueLength (t : ℝ) : Measurable (fun q : QueueSpace m => queueLength q t) := by
  classical
  unfold queueLength numInSystem
  refine Measurable.add ?_ ?_
  · have : (fun q : QueueSpace m => (Finset.univ.filter (fun i => t < q.1.2 i)).card) =
        fun q => ∑ i, if t < q.1.2 i then 1 else 0 := by
      funext q; rw [Finset.card_filter]
    rw [this]
    exact Finset.measurable_sum _ fun i _ => Measurable.ite
      (measurableSet_lt measurable_const ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))
      measurable_const measurable_const
  · apply RevAux.measurable_natCard
    intro k
    have harr : Measurable (fun q : QueueSpace m => arrTime q.1 (fun j => (q.2 j).1) k) :=
      (measurable_fst.comp measurable_fst).add (Finset.measurable_sum _ fun l _ =>
        measurable_fst.comp ((measurable_pi_apply l).comp measurable_snd))
    have hdel : Measurable (fun q : QueueSpace m => delay q.1 (fun j => (q.2 j).1) (fun j => (q.2 j).2) k) := by
      unfold delay
      by_cases h : 0 < m
      · simp only [h, dif_pos]; exact (measurable_pi_apply _).comp (measurable_work k)
      · simp only [h, dif_neg, not_false_eq_true]; exact measurable_const
    have hs : Measurable (fun q : QueueSpace m => (q.2 k).2) :=
      measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd)
    exact (measurableSet_le harr measurable_const).inter
      (measurableSet_lt measurable_const ((harr.add hdel).add hs))

end qmeas

section law

/-- finite rectangle boxes in the queue sample space -/
def Box (R0 : Set ℝ) (R : Fin m → Set ℝ) (K : ℕ) (B D : ℕ → Set ℝ) : Set (QueueSpace m) :=
  {q | q.1.1 ∈ R0 ∧ (∀ i, q.1.2 i ∈ R i) ∧ ∀ k < K, (q.2 k).1 ∈ B k ∧ (q.2 k).2 ∈ D k}

def BoxC (m : ℕ) : Set (Set (QueueSpace m)) :=
  {S | ∃ R0 R K B D, MeasurableSet R0 ∧ (∀ i, MeasurableSet (R i)) ∧ (∀ k, MeasurableSet (B k)) ∧
    (∀ k, MeasurableSet (D k)) ∧ S = Box R0 R K B D}

def extS (K : ℕ) (B : ℕ → Set ℝ) (k : ℕ) : Set ℝ := if k < K then B k else Set.univ

lemma mem_extS {K : ℕ} {B : ℕ → Set ℝ} {k : ℕ} {x : ℝ} : x ∈ extS K B k ↔ (k < K → x ∈ B k) := by
  unfold extS; split_ifs with h <;> simp [h]

lemma measurableSet_extS {K : ℕ} {B : ℕ → Set ℝ} (hB : ∀ k, MeasurableSet (B k)) (k : ℕ) :
    MeasurableSet (extS K B k) := by
  unfold extS; split_ifs
  · exact hB k
  · exact MeasurableSet.univ

lemma box_inter (R0 : Set ℝ) (R : Fin m → Set ℝ) (K : ℕ) (B D : ℕ → Set ℝ)
    (R0' : Set ℝ) (R' : Fin m → Set ℝ) (K' : ℕ) (B' D' : ℕ → Set ℝ) :
    Box R0 R K B D ∩ Box R0' R' K' B' D' =
      Box (R0 ∩ R0') (fun i => R i ∩ R' i) (max K K') (fun k => extS K B k ∩ extS K' B' k)
        (fun k => extS K D k ∩ extS K' D' k) := by
  ext q
  simp only [Box, Set.mem_inter_iff, Set.mem_setOf_eq, mem_extS]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h1', h2', h3'⟩
    exact ⟨⟨h1, h1'⟩, fun i => ⟨h2 i, h2' i⟩, fun k _ =>
      ⟨⟨fun hk => (h3 k hk).1, fun hk => (h3' k hk).1⟩, fun hk => (h3 k hk).2, fun hk => (h3' k hk).2⟩⟩
  · rintro ⟨⟨h1, h1'⟩, h2, h3⟩
    refine ⟨⟨h1, fun i => (h2 i).1, fun k hk => ?_⟩, h1', fun i => (h2 i).2, fun k hk => ?_⟩
    · have := h3 k (lt_max_of_lt_left hk)
      exact ⟨this.1.1 hk, this.2.1 hk⟩
    · have := h3 k (lt_max_of_lt_right hk)
      exact ⟨this.1.2 hk, this.2.2 hk⟩

lemma isPiSystem_BoxC : IsPiSystem (BoxC m) := by
  rintro _ ⟨R0, R, K, B, D, h0, hR, hB, hD, rfl⟩ _ ⟨R0', R', K', B', D', h0', hR', hB', hD', rfl⟩ _
  rw [box_inter]
  exact ⟨_, _, _, _, _, h0.inter h0', fun i => (hR i).inter (hR' i),
    fun k => (measurableSet_extS hB k).inter (measurableSet_extS hB' k),
    fun k => (measurableSet_extS hD k).inter (measurableSet_extS hD' k), rfl⟩

lemma generate_BoxC : (inferInstance : MeasurableSpace (QueueSpace m)) =
    MeasurableSpace.generateFrom (BoxC m) := by
  classical
  apply le_antisymm
  · have c1 : Measurable[MeasurableSpace.generateFrom (BoxC m)] (fun q : QueueSpace m => q.1.1) := by
      intro S hS
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨S, fun _ => Set.univ, 0, fun _ => Set.univ, fun _ => Set.univ, hS, fun _ => MeasurableSet.univ,
        fun _ => MeasurableSet.univ, fun _ => MeasurableSet.univ, ?_⟩
      ext q; simp [Box]
    have c2 : ∀ i, Measurable[MeasurableSpace.generateFrom (BoxC m)] (fun q : QueueSpace m => q.1.2 i) := by
      intro i S hS
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨Set.univ, fun i' => if i' = i then S else Set.univ, 0, fun _ => Set.univ, fun _ => Set.univ,
        MeasurableSet.univ, fun i' => ?_, fun _ => MeasurableSet.univ, fun _ => MeasurableSet.univ, ?_⟩
      · dsimp only; split_ifs; exacts [hS, MeasurableSet.univ]
      · ext q; simp only [Box, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · intro h
          refine ⟨Set.mem_univ _, fun i' => ?_, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
          split_ifs with h'
          · subst h'; exact h
          · exact Set.mem_univ _
        · rintro ⟨_, h, _⟩; simpa using h i
    have c3 : ∀ k, Measurable[MeasurableSpace.generateFrom (BoxC m)] (fun q : QueueSpace m => (q.2 k).1) := by
      intro k S hS
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨Set.univ, fun _ => Set.univ, k + 1, fun l => if l = k then S else Set.univ, fun _ => Set.univ,
        MeasurableSet.univ, fun _ => MeasurableSet.univ, fun l => ?_, fun _ => MeasurableSet.univ, ?_⟩
      · dsimp only; split_ifs; exacts [hS, MeasurableSet.univ]
      · ext q; simp only [Box, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · intro h
          refine ⟨Set.mem_univ _, fun _ => Set.mem_univ _, fun l _ => ⟨?_, Set.mem_univ _⟩⟩
          split_ifs with h'
          · subst h'; exact h
          · exact Set.mem_univ _
        · rintro ⟨_, _, h⟩; simpa using (h k (by omega)).1
    have c4 : ∀ k, Measurable[MeasurableSpace.generateFrom (BoxC m)] (fun q : QueueSpace m => (q.2 k).2) := by
      intro k S hS
      apply MeasurableSpace.measurableSet_generateFrom
      refine ⟨Set.univ, fun _ => Set.univ, k + 1, fun _ => Set.univ, fun l => if l = k then S else Set.univ,
        MeasurableSet.univ, fun _ => MeasurableSet.univ, fun _ => MeasurableSet.univ, fun l => ?_, ?_⟩
      · dsimp only; split_ifs; exacts [hS, MeasurableSet.univ]
      · ext q; simp only [Box, Set.mem_preimage, Set.mem_setOf_eq]
        constructor
        · intro h
          refine ⟨Set.mem_univ _, fun _ => Set.mem_univ _, fun l _ => ⟨Set.mem_univ _, ?_⟩⟩
          split_ifs with h'
          · subst h'; exact h
          · exact Set.mem_univ _
        · rintro ⟨_, _, h⟩; simpa using (h k (by omega)).2
    have c2' : Measurable[MeasurableSpace.generateFrom (BoxC m)] (fun q : QueueSpace m => fun i => q.1.2 i) := by
      letI := MeasurableSpace.generateFrom (BoxC m); exact measurable_pi_lambda _ c2
    have c34 : Measurable[MeasurableSpace.generateFrom (BoxC m)]
        (fun q : QueueSpace m => fun k => ((q.2 k).1, (q.2 k).2)) := by
      letI := MeasurableSpace.generateFrom (BoxC m); exact measurable_pi_lambda _ fun k => (c3 k).prodMk (c4 k)
    have hid : Measurable[MeasurableSpace.generateFrom (BoxC m)]
        (fun q : QueueSpace m => ((q.1.1, fun i => q.1.2 i), fun k => ((q.2 k).1, (q.2 k).2))) :=
      (c1.prodMk c2').prodMk c34
    intro S hS
    exact hid hS
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨R0, R, K, B, D, h0, hR, hB, hD, rfl⟩
    have : Box R0 R K B D = (fun q : QueueSpace m => q.1.1) ⁻¹' R0 ∩ (⋂ i, (fun q : QueueSpace m => q.1.2 i) ⁻¹' R i) ∩
        ⋂ k ∈ Finset.range K, ((fun q : QueueSpace m => (q.2 k).1) ⁻¹' B k ∩ (fun q : QueueSpace m => (q.2 k).2) ⁻¹' D k) := by
      ext q; simp [Box, and_assoc]
    rw [this]
    refine ((measurable_fst.comp measurable_fst h0).inter (MeasurableSet.iInter fun i => ?_)).inter
      (Finset.measurableSet_biInter _ fun k _ => ?_)
    · exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)) (hR i)
    · exact (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd) (hB k)).inter
        (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd) (hD k))

variable {μA μS : Measure ℝ} [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
  [IsProbabilityMeasure (eqLaw μA)] [IsProbabilityMeasure (eqLaw μS)]
variable (hm : 0 < m)

noncomputable def Psi (z : I' m → ℝ) : QueueSpace m := ((T0z z, wz z), fun k => (az z k, svz hm z k))

lemma measurable_Psi : Measurable (Psi hm) :=
  (Measurable.prodMk (measurable_pi_apply _) (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).prodMk
    (measurable_pi_lambda _ fun k => Measurable.prodMk (measurable_pi_apply _) (meas_all hm k).1)

lemma PP_E (R0 : Set ℝ) (R : Fin m → Set ℝ) (K : ℕ) (B : ℕ → Set ℝ)
    (h0 : MeasurableSet R0) (hR : ∀ i, MeasurableSet (R i)) (hB : ∀ k, MeasurableSet (B k)) :
    Measure.infinitePi (RevAux.nuJ m μA μS)
        {z | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} =
      (eqLaw μA R0 * ∏ k ∈ Finset.range K, μA (B k)) * ∏ i, eqLaw μS (R i) := by
  classical
  have hEm : MeasurableSet {z : I' m → ℝ | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} := by
    have : {z : I' m → ℝ | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} =
        (fun z : I' m → ℝ => z (Sum.inl none)) ⁻¹' R0 ∩ ((⋂ i, (fun z : I' m → ℝ => z (Sum.inr (i, none))) ⁻¹' R i) ∩
          ⋂ k ∈ Finset.range K, (fun z : I' m → ℝ => z (Sum.inl (some k))) ⁻¹' B k) := by
      ext z; simp [T0z, wz, az]
    rw [this]
    have hc : ∀ k : I' m, Measurable (fun z : I' m → ℝ => z k) := fun k => measurable_pi_apply k
    exact (hc _ h0).inter ((MeasurableSet.iInter fun i => hc _ (hR i)).inter
      (Finset.measurableSet_biInter _ fun k _ => hc _ (hB k)))
  rw [← RevAux.Lam_map_Rinv, Measure.map_apply RevAux.measurable_Rinv hEm]
  have hset : RevAux.Rinv ⁻¹' {z : I' m → ℝ | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} =
      (Set.pi (↑(Finset.insertNone (Finset.range K))) (fun o : Option ℕ => Option.elim o R0 B)) ×ˢ
        Set.univ.pi (fun i => (fun v : Option ℕ → ℝ => v none) ⁻¹' R i) := by
    ext ⟨w1, w2⟩
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Finset.mem_insertNone, Set.mem_univ, true_implies, T0z, wz, az, RevAux.Rinv, Sum.elim_inl, Sum.elim_inr]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨fun o ho => ?_, h2⟩
      cases o with
      | none => exact h1
      | some k => exact h3 k (Finset.mem_range.mp (ho k rfl))
    · rintro ⟨h1, h2⟩
      refine ⟨h1 none (fun a h => by cases h), h2, fun k hk => ?_⟩
      exact h1 (some k) (fun a h => by cases h; exact Finset.mem_range.mpr hk)
  rw [hset, RevAux.Lam, Measure.prod_prod, Measure.infinitePi_pi, Finset.prod_insertNone, Measure.pi_pi]
  · congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (measurePreserving_eval_infinitePi (RevAux.nu μS) none).measure_preimage (hR i).nullMeasurableSet
  · intro o _
    cases o with
    | none => exact h0
    | some k => exact hB k

lemma box_law (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) (R0 : Set ℝ) (R : Fin m → Set ℝ) (K : ℕ) (B D : ℕ → Set ℝ)
    (h0 : MeasurableSet R0) (hR : ∀ i, MeasurableSet (R i)) (hB : ∀ k, MeasurableSet (B k))
    (hD : ∀ k, MeasurableSet (D k)) :
    (Measure.infinitePi (RevAux.nuJ m μA μS)).map (Psi hm) (Box R0 R K B D) =
      queueMeasure m μA μS (resInit m μA μS) (Box R0 R K B D) := by
  classical
  have hBm : MeasurableSet (Box (m := m) R0 R K B D) := by
    have : Box R0 R K B D = (fun q : QueueSpace m => q.1.1) ⁻¹' R0 ∩ (⋂ i, (fun q : QueueSpace m => q.1.2 i) ⁻¹' R i) ∩
        ⋂ k ∈ Finset.range K, ((fun q : QueueSpace m => (q.2 k).1) ⁻¹' B k ∩ (fun q : QueueSpace m => (q.2 k).2) ⁻¹' D k) := by
      ext q; simp [Box, and_assoc]
    rw [this]
    refine ((measurable_fst.comp measurable_fst h0).inter (MeasurableSet.iInter fun i => ?_)).inter
      (Finset.measurableSet_biInter _ fun k _ => ?_)
    · exact ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)) (hR i)
    · exact (measurable_fst.comp ((measurable_pi_apply k).comp measurable_snd) (hB k)).inter
        (measurable_snd.comp ((measurable_pi_apply k).comp measurable_snd) (hD k))
  rw [Measure.map_apply (measurable_Psi hm) hBm]
  have hpre : Psi hm ⁻¹' Box R0 R K B D =
      {z | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} ∩ {z | ∀ l < K, svz hm z l ∈ D l} := by
    ext z
    simp only [Psi, Box, Set.mem_preimage, Set.mem_setOf_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, fun k hk => (h3 k hk).1⟩, fun k hk => (h3 k hk).2⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, fun k hk => ⟨h3 k hk, h4 k hk⟩⟩
  have hEm : MeasurableSet {z : I' m → ℝ | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} := by
    have : {z : I' m → ℝ | T0z z ∈ R0 ∧ (∀ i, wz z i ∈ R i) ∧ ∀ k < K, az z k ∈ B k} =
        (fun z : I' m → ℝ => z (Sum.inl none)) ⁻¹' R0 ∩ ((⋂ i, (fun z : I' m → ℝ => z (Sum.inr (i, none))) ⁻¹' R i) ∩
          ⋂ k ∈ Finset.range K, (fun z : I' m → ℝ => z (Sum.inl (some k))) ⁻¹' B k) := by
      ext z; simp [T0z, wz, az]
    rw [this]
    have hc : ∀ k : I' m, Measurable (fun z : I' m → ℝ => z k) := fun k => measurable_pi_apply k
    exact (hc _ h0).inter ((MeasurableSet.iInter fun i => hc _ (hR i)).inter
      (Finset.measurableSet_biInter _ fun k _ => hc _ (hB k)))
  rw [hpre, Rprime hm hA hS _ hEm (fun z i j y => by simp only [Set.mem_setOf_eq, upd_T0, upd_w, upd_a]) D hD K,
    PP_E R0 R K B h0 hR hB]
  have hbox : Box (m := m) R0 R K B D = (R0 ×ˢ Set.univ.pi R) ×ˢ
      Set.pi (↑(Finset.range K)) (fun k => B k ×ˢ D k) := by
    ext q; simp [Box, and_assoc]
  rw [hbox, queueMeasure, resInit, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi,
    Measure.infinitePi_pi _ (fun k _ => (hB k).prod (hD k))]
  simp_rw [Measure.prod_prod]
  rw [Finset.prod_mul_distrib]
  ring_nf

theorem law_Psi (hA : IsTimeLaw μA) (hS : IsTimeLaw μS) :
    (Measure.infinitePi (RevAux.nuJ m μA μS)).map (Psi hm) = queueMeasure m μA μS (resInit m μA μS) := by
  haveI : IsProbabilityMeasure ((Measure.infinitePi (RevAux.nuJ m μA μS)).map (Psi hm)) :=
    Measure.isProbabilityMeasure_map (measurable_Psi hm).aemeasurable
  haveI : IsProbabilityMeasure (queueMeasure m μA μS (resInit m μA μS)) := by
    unfold queueMeasure resInit; infer_instance
  refine ext_of_generate_finite (BoxC m) generate_BoxC isPiSystem_BoxC ?_ (by simp only [measure_univ])
  rintro _ ⟨R0, R, K, B, D, h0, hR, hB, hD, rfl⟩
  exact box_law hm hA hS R0 R K B D h0 hR hB hD

end law

section final

theorem coupling (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : IsTimeLaw μA) (hS : IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    (queueMeasure m μA μS (resInit m μA μS)).real {ω | x ≤ (queueLength ω t : ℝ) - m} ≤
      P.real {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} := by
  haveI : IsProbabilityMeasure (eqLaw μA) := by
    rw [← F.law_arr_none]; exact Measure.isProbabilityMeasure_map (F.measurable_arr none).aemeasurable
  haveI : IsProbabilityMeasure (eqLaw μS) := by
    rw [← F.law_srv_none ⟨0, hm⟩]
    exact Measure.isProbabilityMeasure_map (F.measurable_srv ⟨0, hm⟩ none).aemeasurable
  set V : Ω → RevAux.W m := fun ω => ((fun o => F.arr o ω), fun i o => F.srv i o ω) with hVdef
  have hVm : Measurable V := by
    refine Measurable.prodMk (measurable_pi_lambda _ fun o => F.measurable_arr o)
      (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun o => F.measurable_srv i o)
  set Z : Ω → I' m → ℝ := fun ω => RevAux.Rinv (V ω) with hZdef
  have hZm : Measurable Z := RevAux.measurable_Rinv.comp hVm
  have hPZ : P.map Z = Measure.infinitePi (RevAux.nuJ m μA μS) := by
    rw [show Z = RevAux.Rinv ∘ V from rfl, ← Measure.map_map RevAux.measurable_Rinv hVm, RevAux.law_V F,
      RevAux.Lam_map_Rinv]
  have hEQ : MeasurableSet {q : QueueSpace m | x ≤ (queueLength q t : ℝ) - m} :=
    measurableSet_le measurable_const (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp (measurable_queueLength (m := m) t)).sub measurable_const)
  have hgood : ∀ᵐ ω ∂P, Good (T0z (Z ω)) (az (Z ω)) (wz (Z ω)) (Sz (Z ω)) := by
    have := ae_good (m := m) hA hS (μA := μA) (μS := μS)
    rw [← hPZ] at this
    exact ae_of_ae_map hZm.aemeasurable this
  have hmain : queueMeasure m μA μS (resInit m μA μS) {q | x ≤ (queueLength q t : ℝ) - m} ≤
      P {ω | (x : EReal) ≤ supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} := by
    rw [← law_Psi hm hA hS, Measure.map_apply (measurable_Psi hm) hEQ, ← hPZ,
      Measure.map_apply hZm ((measurable_Psi hm) hEQ)]
    refine measure_mono_ae ?_
    filter_upwards [hgood] with ω hg hω
    change x ≤ (queueLength (Psi hm (Z ω)) t : ℝ) - m at hω
    obtain ⟨s, hs0, hst, hs⟩ := pathwise hm hg t ht.le
    change (x : EReal) ≤ ⨆ s : ℝ, ⨆ (_ : 0 ≤ s ∧ s ≤ t), (_ : EReal)
    refine le_trans ?_ (le_iSup₂ (f := fun s (_ : 0 ≤ s ∧ s ≤ t) =>
      ((((F.Ae ω t : ℝ) - F.Ae ω s) - ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s) : ℝ) : EReal)) s ⟨hs0, hst⟩)
    exact EReal.coe_le_coe_iff.mpr (hω.trans hs)
  rw [measureReal_def, measureReal_def]
  exact ENNReal.toReal_mono (measure_ne_top P _) hmain

end final

end LawAux
end GIGnBounds.Tail

theorem solution (m : ℕ) (hm : 0 < m) (μA μS : Measure ℝ) [IsProbabilityMeasure μA] [IsProbabilityMeasure μS]
    (hA : GIGnBounds.Tail.IsTimeLaw μA) (hS : GIGnBounds.Tail.IsTimeLaw μS)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : GIGnBounds.Tail.RenewalFamily Ω P m μA μS) (t x : ℝ) (ht : 0 < t) (hx : 0 < x) :
    (GIGnBounds.Tail.queueMeasure m μA μS (GIGnBounds.Tail.resInit m μA μS)).real
        {ω | x ≤ (GIGnBounds.Tail.queueLength ω t : ℝ) - m} ≤
      P.real {ω | (x : EReal) ≤ GIGnBounds.Tail.supUpTo (fun s => ((F.Ae ω t : ℝ) - F.Ae ω s) -
        ∑ i, ((F.Ne i ω t : ℝ) - F.Ne i ω s)) t} :=
  GIGnBounds.Tail.LawAux.coupling m hm μA μS hA hS Ω P F t x ht hx

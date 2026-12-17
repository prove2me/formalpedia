-- Prove2me | solution 1 for PrivPrivSPA.surplus_add_revenue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:18:11.987523+00:00
-- url     : https://prove2.me/submissions/b255f977-9d0b-4e09-a0e3-49a9b2479d5b

import Definitions.hex_90.hex_7a.Def_PrivPrivSPA_Game
open PrivPrivSPA MeasureTheory ProbabilityTheory
open scoped BigOperators
private lemma maxMeas {N : ℕ} : Measurable (@maxv N) := by
  exact Measurable.iSup fun i => measurable_pi_apply i
private lemma secMeas {N : ℕ} : Measurable (@secmax N) := by
  exact Measurable.iInf fun i => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
private lemma allocMeas {N : ℕ} (i : Fin N) : Measurable (fun b => alloc b i) := by
  classical
  have hm (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) maxMeas
  have hn : Measurable (fun b : Fin N → ℝ => (numMax b : ℝ)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (hm j) measurable_const measurable_const
  exact (hn.inv).ite (hm i) measurable_const
private lemma alloc_sum {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) :
    ∑ i, alloc b i = 1 := by
  classical
  have ht : (Finset.univ.filter (fun i => b i = maxv b)).Nonempty := by
    obtain ⟨i,hi⟩ := exists_eq_ciSup_of_finite (f := b)
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hn : numMax b ≠ 0 := ht.card_pos.ne'
  simp only [alloc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  change (numMax b : ℝ) * _ = 1
  simp [hn]
private lemma alloc_bounds {N : ℕ} [Nonempty (Fin N)] (b : Fin N → ℝ) (i : Fin N) :
    0 ≤ alloc b i ∧ alloc b i ≤ 1 := by
  have h (j) : 0 ≤ alloc b j := by unfold alloc; split <;> positivity
  exact ⟨h i, (Finset.single_le_sum (f := fun j => alloc b j) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq (alloc_sum b)⟩
section
variable {N : ℕ} {P : SymPrior N} {S : Fin N → Type} [∀ i, MeasurableSpace (S i)]
private lemma bid_meas (σ : (i : Fin N) → MixedStrategy (S i)) : Measurable (bidLaw σ) := by
  have (s : (i : Fin N) → S i) : IsProbabilityMeasure (bidLaw σ s) := by
    unfold bidLaw
    infer_instance
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨s, hs, rfl⟩
  simp only [bidLaw, Measure.pi_pi]
  exact Finset.measurable_prod _ fun i _ => ((σ i).κ.measurable_coe (hs i (Set.mem_univ i))).comp (measurable_pi_apply i)

open scoped ProbabilityTheory
private noncomputable def mixedKernel (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) :
    Kernel ((Fin N → ℝ) × ((i : Fin N) → S i)) (Fin N → ℝ) :=
  ⟨fun p => bidLaw σ p.2, (bid_meas σ).comp measurable_snd⟩
private instance (I : InfoStructure P S) (σ : (i : Fin N) → MixedStrategy (S i)) :
    IsMarkovKernel (mixedKernel I σ) := ⟨fun p => by change IsProbabilityMeasure (Measure.pi _); infer_instance⟩

end

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N)
    (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S)
    (σ : (i : Fin N) → MixedStrategy (S i)) (hσ : ∀ i, InBidSpace P.vbar (σ i)) :
    I.surplus σ + I.revenue σ = I.welfare σ := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let Ω := ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ)
  let μ := I.π ⊗ₘ mixedKernel I σ
  let V (p : Ω) := p.1.1
  have hV : Measurable V := measurable_fst.comp measurable_fst
  have hmap : μ.map V = P.law := by
    change μ.map (Prod.fst ∘ Prod.fst) = P.law
    rw [← Measure.map_map measurable_fst measurable_fst]
    change μ.fst.map Prod.fst = _
    rw [Measure.fst_compProd]
    exact I.fst_eq
  let b (p : Ω) (i : Fin N) := max 0 (min (p.2 i) P.vbar)
  let q (p : Ω) := secmax (b p)
  let u (i : Fin N) (p : Ω) := alloc (b p) i * (V p i - q p)
  have hb : Measurable b := measurable_pi_lambda _ fun i =>
    measurable_const.max (((measurable_pi_apply i).comp measurable_snd).min measurable_const)
  have hq : Measurable q := secMeas.comp hb
  have hu (i) : Measurable (u i) := ((allocMeas i).comp hb).mul
    (((measurable_pi_apply i).comp hV).sub hq)
  have hc := P.V_subset P.vbar_isGreatest.1
  have hbds (p : Ω) (i) : b p i ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans hc.2)⟩
  have hqb (p : Ω) : q p ∈ Set.Icc (0 : ℝ) 1 := by
    have coord (i : Fin N) : Nonempty {j : Fin N // j ≠ i} := by
      have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
      obtain ⟨j,hj⟩ := exists_ne i
      exact ⟨⟨j,hj⟩⟩
    have remB (i : Fin N) : (⨆ j : {j : Fin N // j ≠ i}, b p j) ∈ Set.Icc (0:ℝ) 1 := by
      let ⟨j⟩ := coord i
      exact ⟨(hbds p j).1.trans (le_ciSup (Finite.bddAbove_range (fun k : {j : Fin N // j ≠ i} => b p k)) j),
        ciSup_le fun k => (hbds p k).2⟩
    obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, b p j)
    change (⨅ i : Fin N, ⨆ j : {j : Fin N // j ≠ i}, b p j) ∈ _
    rw [← hi]
    exact remB i
  have hv : ∀ᵐ p ∂μ, ∀ i, V p i ∈ Set.Icc (0 : ℝ) 1 := by
    have hs : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := by
      apply ae_iff.mpr
      exact (P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right
    rw [← hmap] at hs
    filter_upwards [ae_of_ae_map hV.aemeasurable hs] with p hp i
    exact P.V_subset (P.support_subset _ hp i)
  have hui (i) : Integrable (u i) μ := by
    apply (integrable_const (1 : ℝ)).mono' (hu i).aestronglyMeasurable
    filter_upwards [hv] with p hp
    change |alloc (b p) i * (V p i - q p)| ≤ 1
    rw [abs_mul,abs_of_nonneg (alloc_bounds _ _).1]
    apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith [(hp i).1,(hqb p).2],by linarith [(hp i).2,(hqb p).1]⟩
  have clip (p : (Fin N → ℝ) × ((i : Fin N) → S i)) : ∀ᵐ x ∂bidLaw σ p.2, b (p,x) = x := by
    have hall (j : Fin N) : ∀ᵐ x ∂bidLaw σ p.2, x j ∈ Set.Icc 0 P.vbar :=
      Measure.tendsto_eval_ae_ae (μ := fun k => (σ k).κ (p.2 k)) (i := j) (ae_iff.mpr (hσ j (p.2 j)))
    filter_upwards [ae_all_iff.mpr hall] with x hx
    exact funext fun j => by
      change max 0 (min (x j) P.vbar) = x j
      rw [min_eq_left (hx j).2, max_eq_right (hx j).1]
  have hU : I.surplus σ = ∫ p, ∑ i, u i p ∂μ := by
    rw [InfoStructure.surplus,integral_finsetSum _ (fun i _ => hui i)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Measure.integral_compProd (hui i)]
    unfold InfoStructure.bidderSurplus
    apply integral_congr_ae
    filter_upwards with p
    apply integral_congr_ae
    filter_upwards [clip p] with x he
    simp [u,q,he,V]

  have hqi : Integrable q μ := (integrable_const (1 : ℝ)).mono' hq.aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (hqb p).1).trans_le (hqb p).2)
  have hR : I.revenue σ = ∫ p, q p ∂μ := by
    rw [Measure.integral_compProd hqi]
    apply integral_congr_ae
    filter_upwards with p
    apply integral_congr_ae
    filter_upwards [clip p] with x he
    simp [q,he]
  rw [hU, hR, ← integral_add (integrable_finsetSum _ fun i _ => hui i) hqi,
    Measure.integral_compProd (f := fun a => (∑ i, u i a) + q a) ((integrable_finsetSum Finset.univ fun i _ => hui i).add hqi)]
  apply integral_congr_ae
  filter_upwards with p
  apply integral_congr_ae
  filter_upwards [clip p] with x he
  change (∑ i, u i (p,x)) + q (p,x) = ∑ i, alloc x i * p.1 i
  simp only [u,q,V,he,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,alloc_sum,one_mul,sub_add_cancel]

-- Prove2me | solution 1 for PrivPrivSPA.equilibrium_low_price_atom_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T18:23:20.347406+00:00
-- url     : https://prove2.me/submissions/09d35853-aca9-4c5c-95d8-b3c45917288a

import Theorems.hex_ab.hex_74.Thm_PrivPrivSPA_raise_bid_payoff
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
variable {N : ℕ}
private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

private lemma own_zero_joint (P : SymPrior N) (S : Fin N → Type) [∀ i, MeasurableSpace (S i)] (I : InfoStructure P S) (i : Fin N) (b : ℝ) :
    ∀ᵐ p ∂I.π, I.ownPosterior i (p.2 i) (Set.Ici b) = 0 → p.1 i < b := by
  let f (p : (Fin N → ℝ) × ((j : Fin N) → S j)) := (p.2 i,p.1 i)
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_snd).prodMk ((measurable_pi_apply i).comp measurable_fst)
  let μ := I.π.map f
  let κ := I.ownPosterior i
  have : IsMarkovKernel κ := by dsimp [κ,InfoStructure.ownPosterior]; infer_instance
  have hκ : Measurable (fun t => κ t (Set.Ici b)) := Kernel.measurable_coe _ measurableSet_Ici
  have hm : MeasurableSet {p : S i × ℝ | κ p.1 (Set.Ici b) = 0 → p.2 < b} := by
    simp only [imp_iff_not_or,Set.ofPred_or]
    exact ((measurableSet_eq_fun (hκ.comp measurable_fst) measurable_const).compl.union
      (measurableSet_lt measurable_snd measurable_const))
  have H : ∀ᵐ p ∂μ, κ p.1 (Set.Ici b) = 0 → p.2 < b := by
    have he : μ.fst ⊗ₘ κ = μ := Measure.disintegrate μ μ.condKernel
    rw [← he]
    apply (Measure.ae_compProd_iff hm).mpr
    filter_upwards with t
    by_cases h : κ t (Set.Ici b) = 0
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with x hx using fun _ => lt_of_not_ge hx
    · filter_upwards with x using fun hz => (h hz).elim
  exact ae_of_ae_map hf.aemeasurable H

private lemma raise_strategy {P : SymPrior N} {S : Fin N → Type} [∀ j, MeasurableSpace (S j)]
    (I : InfoStructure P S) (σ : (j : Fin N) → MixedStrategy (S j)) (hs : ∀ j, I.Admissible j (σ j))
    (i : Fin N) (t : ℝ) (ht : t ∈ Set.Icc 0 P.vbar) :
    let f (s : (j : Fin N) → S j) (b : Fin N → ℝ) :=
      Function.update b i (if I.ownPosterior i (s i) (Set.Ici t) ≠ 0 then max t (b i) else b i)
    ∃ τ : MixedStrategy (S i), I.Admissible i τ ∧
      ∀ s, bidLaw (Function.update σ i τ) s = (bidLaw σ s).map (f s) := by
  classical
  dsimp only
  let G := {u | I.ownPosterior i u (Set.Ici t) ≠ 0}
  have hG : MeasurableSet G := (measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ici) measurable_const).compl
  let g (x : ℝ) := max t x
  have hg : Measurable g := measurable_const.max measurable_id
  let κ := (σ i).κ
  have : IsMarkovKernel κ := (σ i).markov
  have : IsMarkovKernel (κ.map g) := Kernel.IsMarkovKernel.map κ hg
  let τ : MixedStrategy (S i) := ⟨Kernel.piecewise hG (κ.map g) κ,inferInstance⟩
  have hτ (u : S i) : τ.κ u = if u ∈ G then (κ u).map g else κ u := by simp [τ,Kernel.piecewise_apply,Kernel.map_apply _ hg]
  refine ⟨τ,⟨?_,?_⟩,?_⟩
  · intro u
    rw [hτ]
    split
    · rw [Measure.map_apply hg measurableSet_Icc.compl]
      apply measure_mono_null _ ((hs i).1 u)
      intro x hx hin
      exact hx ⟨ht.1.trans (le_max_left _ _),max_le ht.2 hin.2⟩
    · exact (hs i).1 u
  · filter_upwards [(hs i).2] with u hu
    rw [hτ]
    split
    · rename_i h
      let F := {y : ℝ | I.ownPosterior i u (Set.Ici y) = 0}
      have hF : MeasurableSet F := measurableSet_eq_fun (Antitone.measurable (f := fun y : ℝ => I.ownPosterior i u (Set.Ici y)) (fun _ _ h => measure_mono (Set.Ici_subset_Ici.mpr h))) measurable_const
      rw [Measure.map_apply hg hF]
      apply measure_mono_null _ hu
      intro y hy
      by_cases hty : t ≤ y
      · simpa [g,F,max_eq_right hty] using hy
      · exact (h (by simpa [g,F,max_eq_left (le_of_not_ge hty),Set.mem_preimage,Set.mem_setOf_eq] using hy)).elim
    · exact hu
  · intro s
    let f (j : Fin N) (x : ℝ) := if j=i ∧ s i ∈ G then g x else x
    have hf (j) : Measurable (f j) := by
      by_cases h : j=i ∧ s i ∈ G <;> simp [f,h,hg,measurable_id']
    have he (b : Fin N → ℝ) : Function.update b i (if I.ownPosterior i (s i) (Set.Ici t) ≠ 0 then max t (b i) else b i) = fun j => f j (b j) := by
      ext j
      by_cases h : j=i
      · subst j; simp [f,g,G]
      · simp [f,h]
    simp only [bidLaw,he,Measure.pi_map_pi (fun j => (hf j).aemeasurable)]
    congr 1
    funext j
    by_cases h : j=i
    · subst j; by_cases hh : s i ∈ G <;> simp [f,hh,hτ,κ]
    · simp [f,h]
theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (S : Fin N → Type) [∀ i, MeasurableSpace (S i)]
    (I : InfoStructure P S) (σ : (j : Fin N) → MixedStrategy (S j)) (hσ : I.IsBNE σ)
    (K : Kernel ((Fin N → ℝ) × ((j : Fin N) → S j)) (Fin N → ℝ)) [IsMarkovKernel K]
    (hK : ∀ p, K p = bidLaw σ p.2) (t : ℝ) (ht : t ∈ Set.Icc 0 P.vbar) (w : Fin N → ℝ) :
    (I.π ⊗ₘ K).real {z | z.1.1 = w ∧ maxv z.2 < t} * ((∑ i, w i)-maxv w) ≤ N*t := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let Ω := ((Fin N → ℝ) × ((i : Fin N) → S i)) × (Fin N → ℝ)
  let J := I.π ⊗ₘ K
  let A := {z : Ω | z.1.1 = w ∧ maxv z.2 < t}
  have hA : MeasurableSet A := (measurableSet_eq_fun (measurable_fst.comp measurable_fst) measurable_const).inter
    (measurableSet_lt (maxMeas.comp measurable_snd) measurable_const)
  have hmap : J.map Prod.fst = I.π := Measure.fst_compProd _ _
  have hvS : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  have hv : ∀ᵐ z ∂J, ∀ j, z.1.1 j ∈ Set.Icc (0:ℝ) 1 := by
    have H := ae_of_ae_map measurable_fst.aemeasurable (I.fst_eq ▸ hvS)
    exact (ae_of_ae_map measurable_fst.aemeasurable (hmap ▸ H)).mono fun z hz j => P.V_subset (P.support_subset _ hz j)
  have hb : ∀ᵐ z ∂J, ∀ j, z.2 j ∈ Set.Icc 0 P.vbar := by
    apply Measure.ae_compProd_of_ae_ae
    · simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun j => ((measurable_pi_apply j).comp measurable_snd) measurableSet_Icc
    filter_upwards with p
    rw [hK]
    exact ae_all_iff.mpr fun j => Measure.tendsto_eval_ae_ae (μ := fun l => (σ l).κ (p.2 l)) (i := j)
      (ae_iff.mpr ((hσ.1 j).1 (p.2 j)))
  let G (i : Fin N) := A.indicator (fun z : Ω => (1-alloc z.2 i)*w i)
  have hG (i : Fin N) : Integrable (G i) J := by
    apply (integrable_const |w i|).mono' ((((measurable_const.sub ((allocMeas i).comp measurable_snd)).mul measurable_const).indicator hA).aestronglyMeasurable)
    filter_upwards with z
    change ‖G i z‖ ≤ |w i|
    by_cases h : z ∈ A
    · simp only [G,Set.indicator_of_mem h,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr (alloc_bounds _ _).2)]
      exact mul_le_of_le_one_left (abs_nonneg (w i)) (sub_le_self _ (alloc_bounds z.2 i).1)
    · simp [G,h]
  have hgain (i : Fin N) : ∫ z, G i z ∂J ≤ t := by
    let good (u : S i) := I.ownPosterior i u (Set.Ici t) ≠ 0
    have hg : MeasurableSet {u | good u} := (measurableSet_eq_fun (Kernel.measurable_coe _ measurableSet_Ici) measurable_const).compl
    let f (s : (j : Fin N) → S j) (b : Fin N → ℝ) := Function.update b i (if good (s i) then max t (b i) else b i)
    have hmf : Measurable (fun z : Ω => f z.1.2 z.2) := by
      apply measurable_pi_lambda
      intro j
      by_cases hj : j=i
      · subst j; simp only [f,Function.update_self]
        exact Measurable.ite ((((measurable_pi_apply i).comp measurable_snd).comp measurable_fst) hg)
          (measurable_const.max ((measurable_pi_apply i).comp measurable_snd)) ((measurable_pi_apply i).comp measurable_snd)
      · simp only [f,Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_snd
    obtain ⟨τ,hτ,hmap'⟩ := raise_strategy I σ hσ.1 i t ht
    let payoff (z : Ω) (d : Fin N → ℝ) := alloc d i*(z.1.1 i-secmax d)
    have hI (d : Ω → Fin N → ℝ) (hm : Measurable d) (hd : ∀ᵐ z ∂J, ∀ j, d z j ∈ Set.Icc 0 P.vbar) :
        Integrable (fun z => payoff z (d z)) J := by
      apply (integrable_const (1:ℝ)).mono' (((allocMeas i).comp hm).mul
        ((((measurable_pi_apply i).comp measurable_fst).comp measurable_fst).sub (secMeas.comp hm))).aestronglyMeasurable
      filter_upwards [hv,hd] with z hv hd
      obtain ⟨j,hj⟩ := price_member hN (d z)
      change |alloc (d z) i * (z.1.1 i-secmax (d z))| ≤ 1
      rw [abs_mul,abs_of_nonneg (alloc_bounds _ _).1,← hj]
      apply mul_le_one₀ (alloc_bounds _ _).2 (abs_nonneg _)
      exact abs_le.mpr ⟨by linarith [(hv i).1,(hd j).2,(P.V_subset P.vbar_isGreatest.1).2],by linarith [(hv i).2,(hd j).1]⟩
    have hI0 := hI Prod.snd measurable_snd hb
    have hI1 := hI _ hmf (by
      filter_upwards [hb] with z hz j
      by_cases h : j=i
      · subst j; simp only [f,Function.update_self]; split
        · exact ⟨ht.1.trans (le_max_left _ _),max_le ht.2 (hz i).2⟩
        · exact hz i
      · simpa [f,h] using hz j)
    have hp0 : ∫ z, payoff z z.2 ∂J = I.bidderSurplus σ i := by
      rw [Measure.integral_compProd hI0]
      simp only [hK,InfoStructure.bidderSurplus,payoff]
    have hp1 : ∫ z, payoff z (f z.1.2 z.2) ∂J = I.bidderSurplus (Function.update σ i τ) i := by
      rw [Measure.integral_compProd hI1,InfoStructure.bidderSurplus]
      apply integral_congr_ae
      filter_upwards with p
      rw [hK,hmap']
      have hf : Measurable (f p.2) := hmf.comp (measurable_const.prodMk measurable_id)
      exact (integral_map (f := fun d => alloc d i*(p.1 i-secmax d)) (μ := bidLaw σ p.2) hf.aemeasurable (((allocMeas i).mul (measurable_const.sub secMeas)).aestronglyMeasurable)).symm
    have hcov := ae_of_ae_map measurable_fst.aemeasurable (hmap ▸ own_zero_joint P S I i t)
    have hpoint : (fun z => G i z - t) ≤ᵐ[J] fun z => payoff z (f z.1.2 z.2) - payoff z z.2 := by
      filter_upwards [hv,hb,hcov] with z hz hb' hcover
      have hu := raise_bid_payoff hN i z.2 (z.1.1 i) t ht.1 (hz i).1 (fun j => (hb' j).1) (f z.1.2 z.2)
        (fun j h => Function.update_of_ne h ..)
        (by simp only [f,Function.update_self]; split <;> simp)
        (fun ht' => by simp [f,good,show good (z.1.2 i) from fun H => (hcover H).not_ge ht'])
      apply le_trans _ hu
      by_cases h : z ∈ A
      · simp [G,Set.indicator_of_mem h,h.2,h.1]
      · simp only [G,Set.indicator_of_notMem h,Pi.zero_apply,zero_sub]
        split
        · linarith [mul_nonneg (sub_nonneg.mpr (alloc_bounds z.2 i).2) (hz i).1]
        · simp
    have hh := integral_mono_ae ((hG i).sub (integrable_const t)) (hI1.sub hI0) hpoint
    simp only [Pi.sub_apply] at hh
    rw [integral_sub (hG i) (integrable_const t),integral_sub hI1 hI0,hp0,hp1,integral_const] at hh
    have H := hσ.2 i τ hτ
    simp only [probReal_univ,one_smul] at hh
    linarith
  have hl : (fun z : Ω => A.indicator (fun _ => (∑ i, w i)-maxv w) z) ≤ᵐ[J] fun z => ∑ i, G i z := by
    filter_upwards with z
    by_cases h : z ∈ A
    · simp only [G,Set.indicator_of_mem h,sub_mul,one_mul,Finset.sum_sub_distrib,sub_le_sub_iff_left]
      calc
        (∑ i, alloc z.2 i*w i) ≤ ∑ i, alloc z.2 i*maxv w := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_ciSup (Finite.bddAbove_range w) i) (alloc_bounds _ _).1
        _ = _ := by rw [← Finset.sum_mul,alloc_sum,one_mul]
    · simp [G,h]
  have hh := integral_mono_ae ((integrable_const _).indicator hA) (integrable_finsetSum _ fun i _ => hG i) hl
  rw [integral_indicator_const _ hA,integral_finsetSum _ fun i _ => hG i] at hh
  exact hh.trans (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hgain i))

-- Prove2me | solution 1 for PrivPrivSPA.local_winner_kernels
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:40:19.466835+00:00
-- url     : https://prove2.me/submissions/44ea1bda-c198-4f2b-a23d-be2bb066d1a7

import Definitions.hex_06.hex_50.Def_PrivPrivSPA_Conditions
import Theorems.hex_8a.hex_85.Thm_PrivPrivSPA_local_mean_kernel
import Theorems.hex_04.hex_4c.Thm_PrivPrivSPA_maximum_mean_and_dispersion
import Theorems.hex_84.hex_f5.Thm_PrivPrivSPA_modifiedPrior_eq_max_law
import Theorems.hex_54.hex_8e.Thm_PrivPrivSPA_winner_mean_price_translate
open MeasureTheory ProbabilityTheory PrivPrivSPA
open scoped ENNReal
variable {N : ℕ}
private lemma perm_prior (P : SymPrior N) (e : Equiv.Perm (Fin N)) :
    P.law.map (fun v => v ∘ e) = P.law := by
  classical
  have hm : Measurable (fun v : Fin N → ℝ => v ∘ e) :=
    measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  unfold SymPrior.law
  rw [PMF.toMeasure_map _ _ hm]
  congr 1
  ext v
  rw [PMF.map_apply, tsum_eq_single (v ∘ e.symm)]
  · simp only [Function.comp_def,Equiv.symm_apply_apply,if_true]
    exact P.symm e.symm v
  · intro w hw
    rw [if_neg]
    intro hc
    apply hw
    subst v
    ext i
    simp
private lemma weight_perm (e : Equiv.Perm (Fin N)) (v : Fin N → ℝ) (i : Fin N) :
    tieWeight i (v ∘ e) = tieWeight (e i) v := by
  classical
  have hm : maxv (v ∘ e) = maxv v := e.iSup_comp
  have hc : numMax (v ∘ e) = numMax v := by
    unfold numMax
    apply Finset.card_bij (fun j _ => e j)
    · simp [hm]
    · intro _ _ _ _ h
      exact e.injective h
    · intro j hj
      refine ⟨e.symm j, ?_, e.apply_symm_apply _⟩
      simpa [hm] using hj
  simp [tieWeight,hm,hc]

private lemma weight_meas (i : Fin N) : Measurable (tieWeight i) := by
  classical
  have hm : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have he (j : Fin N) := measurableSet_eq_fun (measurable_pi_apply (X := fun _ : Fin N => ℝ) j) hm
  have hc : Measurable (fun v : Fin N → ℝ => (numMax v : ℝ≥0∞)) := by
    simp only [numMax, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.measurable_sum _ fun j _ => Measurable.ite (he j) measurable_const measurable_const
  exact hc.inv.ite (he i) measurable_const

private lemma weight_total [Nonempty (Fin N)] (v : Fin N → ℝ) : ∑ i, tieWeight i v = 1 := by
  classical
  obtain ⟨k,hk⟩ := exists_eq_ciSup_of_finite (f := v)
  have hn : numMax v ≠ 0 := (Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩).ne'
  simp only [tieWeight, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by exact_mod_cast hn) (ENNReal.natCast_ne_top _)

private lemma weight_mass (P : SymPrior N) (i : Fin N) :
    ∫⁻ v, tieWeight i v ∂P.law = (N : ℝ≥0∞)⁻¹ := by
  classical
  let : Nonempty (Fin N) := ⟨i⟩
  let : IsProbabilityMeasure P.law := by unfold SymPrior.law; infer_instance
  have hn : (N : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt i.pos)
  have he (j : Fin N) : ∫⁻ v, tieWeight j v ∂P.law = ∫⁻ v, tieWeight i v ∂P.law := by
    let e := Equiv.swap i j
    have h := lintegral_map (weight_meas i) (measurable_pi_lambda _ (fun k : Fin N => measurable_pi_apply (e k)))
      (μ := P.law)
    rw [show (fun (a : Fin N → ℝ) k => a (e k)) = (fun a => a ∘ e) from rfl, perm_prior] at h
    change _ = ∫⁻ v, tieWeight i (v ∘ e) ∂P.law at h
    simpa only [weight_perm, e, Equiv.swap_apply_left] using h.symm
  have hsum : (N : ℝ≥0∞) * (∫⁻ v, tieWeight i v ∂P.law) = 1 := by
    calc
      _ = ∑ j : Fin N, ∫⁻ v, tieWeight j v ∂P.law := by simp [he]
      _ = ∫⁻ v, ∑ j, tieWeight j v ∂P.law := (lintegral_finsetSum _ fun j _ => weight_meas j).symm
      _ = _ := by simp [weight_total]
  calc
    _ = (N : ℝ≥0∞)⁻¹ * (N * ∫⁻ v, tieWeight i v ∂P.law) := by rw [← mul_assoc,ENNReal.inv_mul_cancel hn (by simp),one_mul]
    _ = _ := by rw [hsum,mul_one]


private lemma tie_prob (P : SymPrior N) (i : Fin N) : IsProbabilityMeasure (tieWeightedLaw P i) := by
  constructor
  simp [tieWeightedLaw,Measure.smul_apply,withDensity_apply,weight_mass,ENNReal.mul_inv_cancel,
    show (N:ℝ≥0∞) ≠ 0 by exact_mod_cast (Nat.ne_of_gt i.pos)]
private lemma tie_ae (P : SymPrior N) (i : Fin N) :
    ∀ᵐ v ∂tieWeightedLaw P i, v i = maxv v ∧ v ∈ P.pmf.support := by
  classical
  apply Measure.ae_smul_measure
  apply (ae_withDensity_iff (weight_meas i)).mpr
  have h : ∀ᵐ v ∂P.law, v ∈ P.pmf.support := ae_iff.mpr
    ((P.pmf.toMeasure_apply_eq_zero_iff P.pmf.support_countable.measurableSet.compl).mpr disjoint_compl_right)
  filter_upwards [h] with v hv hn
  exact ⟨by by_contra h; simp [tieWeight,h] at hn,hv⟩

private lemma sbar_meas (a b : ℝ) (i : Fin N) : MeasurableSet (sbar a b i) := by
  unfold sbar
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter fun j => measurable_pi_apply j measurableSet_Ioo).inter
    (measurableSet_eq_fun (measurable_pi_apply i) (Measurable.iSup fun j => measurable_pi_apply j))
private lemma phi_prob {a b : ℝ} (hab : a < b) (i : Fin N) : IsProbabilityMeasure (phiWin a b i) := by
  let : Nonempty (Fin N) := ⟨i⟩
  let t := (a+b)/2
  let B (j : Fin N) := if j = i then Set.Ioo t b else Set.Ioo a t
  have hpos : 0 < volume (Set.univ.pi B) := by
    rw [volume_pi_pi]
    apply pos_iff_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply ne_of_gt
    dsimp only [B]
    split <;> rw [Real.volume_Ioo,ENNReal.ofReal_pos] <;> dsimp [t] <;> linarith
  have hsub : Set.univ.pi B ⊆ sbar a b i := by
    intro s hs
    have hi : s i ∈ Set.Ioo t b := by simpa [B] using hs i (Set.mem_univ _)
    have hj (j) (h : j ≠ i) : s j ∈ Set.Ioo a t := by simpa [B,h] using hs j (Set.mem_univ _)
    refine ⟨fun j => ?_, le_antisymm (le_ciSup (Finite.bddAbove_range s) i) (ciSup_le fun j => ?_)⟩
    · by_cases h : j = i
      · subst j; exact ⟨lt_trans (by dsimp [t]; linarith) hi.1,hi.2⟩
      · exact ⟨(hj j h).1,(hj j h).2.trans (hi.1.trans hi.2)⟩
    · by_cases h : j = i
      · simp [h]
      · exact ((hj j h).2.trans hi.1).le
  have hfin : volume (sbar a b i) ≠ ∞ := by
    apply ne_top_of_le_ne_top (b := volume (Set.univ.pi (fun _ : Fin N => Set.Ioo a b))) _ (measure_mono (fun s (h : s ∈ sbar a b i) j _ => h.1 j))
    simp [Real.volume_Ioo,volume_pi_pi]
  constructor
  simp [phiWin,Measure.smul_apply,ENNReal.inv_mul_cancel (hpos.trans_le (measure_mono hsub)).ne' hfin]

private lemma price_member (hN : 2 ≤ N) (s : Fin N → ℝ) : ∃ j, s j = secmax s := by
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  obtain ⟨i,hi⟩ := exists_eq_ciInf_of_finite (f := fun i : Fin N => ⨆ j : {j : Fin N // j ≠ i}, s j)
  obtain ⟨k,hk⟩ := exists_ne i
  let : Nonempty {j : Fin N // j ≠ i} := ⟨⟨k,hk⟩⟩
  obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := fun j : {j : Fin N // j ≠ i} => s j)
  exact ⟨j,hj.trans hi⟩

theorem solution {N : ℕ} (hN : 2 ≤ N) (P : SymPrior N) (hP : P.MaxNondegenerate) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ P.vbar ∧ ∀ i : Fin N,
      (tieWeightedLaw P i) {v | b ≤ v i} ≠ 0 ∧
      ∃ K : Kernel (Fin N → ℝ) (Fin N → ℝ), IsMarkovKernel K ∧
        K ∘ₘ phiWin a b i = tieWeightedLaw P i ∧
        (∀ s, tieWeightedLaw P i ≪ K s ∧ K s ≪ tieWeightedLaw P i) ∧
        ∀ᵐ s ∂phiWin a b i, interim K s i = secmax s := by
  classical
  let : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  let m := P.welMax
  let D := ∫ v, (maxv v-m)*maxv v ∂P.law
  obtain ⟨hm,hmbar,⟨w,hw,hwm⟩,hD⟩ := maximum_mean_and_dispersion hN P hP
  change 0 < m at hm
  change m < maxv w at hwm
  change 0 < D at hD
  let L := min (m/2) (min ((maxv w-m)/2) (D/4))
  have hL : 0 < L := lt_min (by positivity) (lt_min (by linarith) (by positivity))
  have hLm : L ≤ m/2 := min_le_left _ _
  have hLw : L ≤ (maxv w-m)/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hLD : L ≤ D/4 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨r,⟨hr0,hrL⟩,hr⟩ := winner_mean_price_translate hN L hL
  let a := m-r
  let b := a+L
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hbw : b ≤ maxv w := by dsimp [a,b]; linarith
  have hwbar : maxv w ≤ P.vbar := by
    obtain ⟨j,hj⟩ := exists_eq_ciSup_of_finite (f := w)
    exact hj.ge.trans (P.vbar_isGreatest.2 (P.support_subset _ hw j))
  refine ⟨a,b,ha,hab,hbw.trans hwbar,?_⟩
  intro i
  let μ := tieWeightedLaw P i
  let ν := phiWin a b i
  let : IsProbabilityMeasure μ := tie_prob P i
  let : IsProbabilityMeasure ν := phi_prob hab i
  let g (v : Fin N → ℝ) := v i
  have hg : Measurable g := measurable_pi_apply i
  have hmM : Measurable (@maxv N) := Measurable.iSup fun j => measurable_pi_apply j
  have hmap : μ.map g = P.law.map maxv := modifiedPrior_eq_max_law hN P i
  have tail : μ {v | b ≤ v i} ≠ 0 := by
    intro hz
    have he := congrArg (fun (z : Measure ℝ) => z (Set.Ici b)) hmap
    rw [Measure.map_apply hg measurableSet_Ici,Measure.map_apply hmM measurableSet_Ici] at he
    have hd : P.law {w} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hbw) (he.symm.trans hz)
    exact hw ((P.pmf.toMeasure_apply_singleton w (measurableSet_singleton w)).symm.trans hd)
  refine ⟨tail,?_⟩
  have transfer (f : ℝ → ℝ) (hf : Measurable f) :
      ∫ v, f (g v) ∂μ = ∫ v, f (maxv v) ∂P.law := by
    rw [← integral_map hg.aemeasurable hf.aestronglyMeasurable,hmap,integral_map hmM.aemeasurable hf.aestronglyMeasurable]
  have meanG : ∫ v, g v ∂μ = m := transfer id measurable_id
  have dispG : ∫ v, (g v-m)*g v ∂μ = D := transfer _ ((measurable_id.sub measurable_const).mul measurable_id)
  have gb : ∀ᵐ v ∂μ, g v ∈ Set.Icc (0:ℝ) 1 := (tie_ae P i).mono fun v hv => P.V_subset (P.support_subset _ hv.2 i)
  have hs : Measurable (@secmax N) := Measurable.iInf fun k => Measurable.iSup fun j => measurable_pi_apply (j : Fin N)
  let q (s : Fin N → ℝ) := max a (min (secmax s) b)
  have hq : Measurable q := measurable_const.max (hs.min measurable_const)
  have hqb (s) : q s ∈ Set.Icc a b := ⟨le_max_left _ _,max_le hab.le (min_le_right _ _)⟩
  have hae : ∀ᵐ s ∂ν, q s = secmax s := by
    have H : ∀ᵐ s ∂ν, s ∈ sbar a b i := Measure.ae_smul_measure (ae_restrict_mem (sbar_meas _ _ _)) _
    filter_upwards [H] with s h
    obtain ⟨j,hj⟩ := price_member hN s
    simp only [q,← hj,min_eq_left (h.1 j).2.le,max_eq_right (h.1 j).1.le]
  have hqi : Integrable q ν := (integrable_const b).mono' hq.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => (Real.norm_of_nonneg (ha.trans (hqb s).1)).trans_le (hqb s).2)
  have hqm : ∫ s, q s ∂ν = m := by
    rw [integral_congr_ae hae]
    exact (hr a i).trans (by dsimp [a]; ring)
  let u (s : Fin N → ℝ) := (q s-m)/D
  have hub (s) : |u s| ≤ 1/2 := by
    rw [abs_le]
    obtain ⟨hl,hh⟩ := hqb s
    dsimp [b,a] at hl hh
    exact ⟨(le_div_iff₀ hD).mpr (by linarith),(div_le_iff₀ hD).mpr (by linarith)⟩
  have hum : ∫ s, u s ∂ν = 0 := by
    simp only [u,integral_div,integral_sub hqi (integrable_const m),hqm,integral_const,probReal_univ,one_smul,sub_self,zero_div]
  obtain ⟨K,hK,hKμ,hKs⟩ := local_mean_kernel μ ν g hg gb m meanG u ((hq.sub measurable_const).div_const D) hub hum
  refine ⟨K,hK,hKμ,fun s => (hKs s).1,?_⟩
  filter_upwards [hae] with s hs'
  change ∫ v, g v ∂K s = _
  rw [(hKs s).2,dispG,show u s = (q s-m)/D from rfl,div_mul_cancel₀ _ hD.ne',hs']
  ring

-- Prove2me | solution 1 for PrivBayesTest.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:09:15.606835+00:00
-- url     : https://prove2.me/submissions/c52c0ebb-e460-45d0-bc36-e8886e355ea5

import Mathlib
import Definitions.hex_db.hex_6d.Def_FoundationsRL_DECLower_tvDist
import Definitions.hex_1e.hex_43.Def_PrivLearn_Generic_Privacy
import Definitions.hex_18.hex_c1.Def_PrivBayesTest_bayesRisk
import Definitions.hex_51.hex_45.Def_PrivBayesTest_privChernoff
import Theorems.hex_15.hex_e5.Thm_PrivBayesTest_theorem_1_3
import Theorems.hex_36.hex_43.Thm_PrivBayesTest_corollary_C_2
import Theorems.hex_07.hex_5c.Thm_PrivBayesTest_lemma_B_1

section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.KL

/-! ### Coupling -/

section Coupling

variable {X : Type*} [MeasurableSpace X]

def cfst : X ⊕ X × X → X := Sum.elim id Prod.fst
def csnd : X ⊕ X × X → X := Sum.elim id Prod.snd
def cflag : Set (X ⊕ X × X) := Set.range Sum.inr

lemma measurable_cfst : Measurable (cfst : X ⊕ X × X → X) :=
  measurable_fun_sum measurable_id measurable_fst

lemma measurable_csnd : Measurable (csnd : X ⊕ X × X → X) :=
  measurable_fun_sum measurable_id measurable_snd

lemma measurableSet_cflag : MeasurableSet (cflag : Set (X ⊕ X × X)) :=
  measurableSet_range_inr

lemma ceq_of_notMem (ω : X ⊕ X × X) (h : ω ∉ cflag) : cfst ω = csnd ω := by
  cases ω with
  | inl y => rfl
  | inr p => exact absurd ⟨p, rfl⟩ h

lemma exists_coupling (Q Q' : Measure X) [IsProbabilityMeasure Q] [IsProbabilityMeasure Q'] :
    ∃ γ : Measure (X ⊕ X × X), IsProbabilityMeasure γ ∧ γ.map cfst = Q ∧ γ.map csnd = Q' ∧
      γ.real cflag = FoundationsRL.DECLower.tvDist Q Q' := by
  set ρ := Q + Q' with hρ
  set q := Q.rnDeriv ρ with hq
  set q' := Q'.rnDeriv ρ with hq'
  have hqm : Measurable q := Measure.measurable_rnDeriv _ _
  have hq'm : Measurable q' := Measure.measurable_rnDeriv _ _
  have hQρ : Q ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right Q'
  have hQ'ρ : Q' ≪ ρ := by
    rw [hρ, add_comm]; exact Measure.AbsolutelyContinuous.rfl.add_right Q
  set m := ρ.withDensity (fun x => min (q x) (q' x)) with hm
  set a := ρ.withDensity (fun x => q x - q' x) with ha
  set b := ρ.withDensity (fun x => q' x - q x) with hb
  have hmin : Measurable (fun x => min (q x) (q' x)) := hqm.min hq'm
  have hQ : Q = m + a := by
    rw [hm, ha, ← withDensity_add_left hmin]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q ρ hQρ]
    congr 1
    funext x
    simp only [Pi.add_apply, ← hq]
    rcases le_total (q x) (q' x) with h | h
    · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
    · rw [min_eq_right h, add_tsub_cancel_of_le h]
  have hQ' : Q' = m + b := by
    rw [hm, hb, ← withDensity_add_left hmin]
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq Q' ρ hQ'ρ]
    congr 1
    funext x
    simp only [Pi.add_apply, ← hq']
    rcases le_total (q x) (q' x) with h | h
    · rw [min_eq_left h, add_tsub_cancel_of_le h]
    · rw [min_eq_right h, tsub_eq_zero_of_le h, add_zero]
  have hm1 : m Set.univ + a Set.univ = 1 := by
    rw [← Measure.add_apply, ← hQ, measure_univ]
  have hm2 : m Set.univ + b Set.univ = 1 := by
    rw [← Measure.add_apply, ← hQ', measure_univ]
  have hmt : m Set.univ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hm1 ▸ le_self_add)
  set t := a Set.univ with ht
  have hbt : b Set.univ = t := (ENNReal.add_right_inj hmt).1 (hm2.trans hm1.symm)
  have htt : t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hm1 ▸ le_add_self)
  haveI : IsFiniteMeasure m := ⟨hmt.lt_top⟩
  haveI : IsFiniteMeasure a := ⟨htt.lt_top⟩
  haveI : IsFiniteMeasure b := ⟨hbt ▸ htt.lt_top⟩
  have hcancel : ∀ c : Measure X, c Set.univ = t → t⁻¹ • t • c = c := by
    intro c hc
    by_cases h0 : t = 0
    · have : c = 0 := Measure.measure_univ_eq_zero.1 (hc.trans h0)
      simp [this]
    · rw [smul_smul, ENNReal.inv_mul_cancel h0 htt, one_smul]
  set π := t⁻¹ • (a.prod b) with hπ
  set γ : Measure (X ⊕ X × X) := m.map Sum.inl + π.map Sum.inr with hγ
  have hfst : γ.map cfst = Q := by
    rw [hγ, Measure.map_add _ _ measurable_cfst, Measure.map_map measurable_cfst measurable_inl,
      Measure.map_map measurable_cfst measurable_inr]
    have e1 : (cfst ∘ Sum.inl : X → X) = id := rfl
    have e2 : (cfst ∘ Sum.inr : X × X → X) = Prod.fst := rfl
    rw [e1, e2, Measure.map_id, hπ, Measure.map_smul, Measure.map_fst_prod, hbt,
      hcancel a ht.symm, ← hQ]
  have hsnd : γ.map csnd = Q' := by
    rw [hγ, Measure.map_add _ _ measurable_csnd, Measure.map_map measurable_csnd measurable_inl,
      Measure.map_map measurable_csnd measurable_inr]
    have e1 : (csnd ∘ Sum.inl : X → X) = id := rfl
    have e2 : (csnd ∘ Sum.inr : X × X → X) = Prod.snd := rfl
    rw [e1, e2, Measure.map_id, hπ, Measure.map_smul, Measure.map_snd_prod, ← ht,
      hcancel b hbt, ← hQ']
  have hprob : IsProbabilityMeasure γ := by
    refine ⟨?_⟩
    have := congrArg (fun μ : Measure X => μ Set.univ) hfst
    simpa [Measure.map_apply measurable_cfst MeasurableSet.univ] using this
  refine ⟨γ, hprob, hfst, hsnd, ?_⟩
  have hflag : γ cflag = t := by
    rw [hγ, Measure.add_apply, Measure.map_apply measurable_inl measurableSet_cflag,
      Measure.map_apply measurable_inr measurableSet_cflag]
    have e1 : (Sum.inl ⁻¹' cflag : Set X) = ∅ := by
      ext x; simp [cflag]
    have e2 : (Sum.inr ⁻¹' cflag : Set (X × X)) = Set.univ := by
      ext x; simp [cflag]
    rw [e1, e2, measure_empty, zero_add, hπ, Measure.smul_apply, smul_eq_mul,
      ← Set.univ_prod_univ, Measure.prod_prod, hbt, ← ht]
    by_cases h0 : t = 0
    · simp [h0]
    · rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htt, one_mul]
  rw [measureReal_def, hflag]
  -- total variation
  have hdiff : ∀ s : Set X, (Q s).toReal - (Q' s).toReal = (a s).toReal - (b s).toReal := by
    intro s
    have h1 : Q s = m s + a s := by rw [← Measure.add_apply, ← hQ]
    have h2 : Q' s = m s + b s := by rw [← Measure.add_apply, ← hQ']
    rw [h1, h2, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hub : ∀ s : Set X, |(Q s).toReal - (Q' s).toReal| ≤ t.toReal := by
    intro s
    rw [hdiff, abs_le]
    have h1 : (a s).toReal ≤ t.toReal :=
      ENNReal.toReal_mono htt (ht ▸ measure_mono (Set.subset_univ _))
    have h2 : (b s).toReal ≤ t.toReal :=
      ENNReal.toReal_mono htt (hbt ▸ measure_mono (Set.subset_univ _))
    have h3 : 0 ≤ (a s).toReal := ENNReal.toReal_nonneg
    have h4 : 0 ≤ (b s).toReal := ENNReal.toReal_nonneg
    constructor <;> linarith
  set A : Set X := {x | q' x < q x} with hA
  have hAm : MeasurableSet A := measurableSet_lt hq'm hqm
  have hbA : b A = 0 := by
    rw [hb, withDensity_apply _ hAm]
    refine setLIntegral_eq_zero hAm fun x hx => ?_
    exact tsub_eq_zero_of_le (le_of_lt hx)
  have haA : a Aᶜ = 0 := by
    rw [ha, withDensity_apply _ hAm.compl]
    refine setLIntegral_eq_zero hAm.compl fun x hx => ?_
    exact tsub_eq_zero_of_le (not_lt.1 hx)
  have haA' : a A = t := by
    rw [ht, ← measure_add_measure_compl (μ := a) hAm, haA, add_zero]
  unfold FoundationsRL.DECLower.tvDist
  haveI : Nonempty {s : Set X // MeasurableSet s} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  refine le_antisymm ?_ (ciSup_le fun s => hub s.1)
  refine le_ciSup_of_le ⟨t.toReal, ?_⟩ ⟨A, hAm⟩ ?_
  · rintro _ ⟨s, rfl⟩; exact hub s.1
  · simp only [hdiff, hbA, haA', ENNReal.toReal_zero, sub_zero]
    exact le_abs_self _

end Coupling

lemma tvDist_nonneg' {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    0 ≤ FoundationsRL.DECLower.tvDist μ ν :=
  Real.iSup_nonneg fun _ => abs_nonneg _

end PrivBayesTest.Dev.KL
end

section
set_option autoImplicit false

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace PrivBayesTest.Dev.KL

/-- weak law of large numbers under `Measure.pi`. -/
lemma lln_pi {Ω : Type*} [MeasurableSpace Ω] (lam : Measure Ω) [IsProbabilityMeasure lam]
    (Z : Ω → ℝ) (hZm : Measurable Z) (hZ : Integrable Z lam) (a : ℝ) (ha : ∫ ω, Z ω ∂lam < a) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => lam))
      {z | (n : ℝ) * a ≤ ∑ i, Z (z i)}) atTop (𝓝 0) := by
  set μ := Measure.infinitePi (fun _ : ℕ => lam) with hμ
  set Y : ℕ → (ℕ → Ω) → ℝ := fun i ω => Z (ω i) with hY
  have hmp : ∀ i : ℕ, MeasurePreserving (fun ω : ℕ → Ω => ω i) μ lam := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => lam) i
  have hYm : ∀ i, Measurable (Y i) := fun i => hZm.comp (measurable_pi_apply i)
  have hint : Integrable (Y 0) μ := (hmp 0).integrable_comp_of_integrable hZ
  have hindep : Pairwise (Function.onFun (fun f g => IndepFun f g μ) Y) := by
    have h : iIndepFun Y μ := iIndepFun_infinitePi (P := fun _ : ℕ => lam)
      (X := fun _ => Z) (fun _ => hZm)
    exact fun i j hij => h.indepFun hij
  have hid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ := by
    intro i
    refine ⟨(hYm i).aemeasurable, (hYm 0).aemeasurable, ?_⟩
    have e : ∀ j, μ.map (Y j) = lam.map Z := by
      intro j
      have : Y j = Z ∘ fun ω : ℕ → Ω => ω j := rfl
      rw [this, ← Measure.map_map hZm (measurable_pi_apply j), (hmp j).map_eq]
    rw [e i, e 0]
  have hslln := strong_law_ae_real Y hint hindep hid
  have hE : ∫ ω, Y 0 ω ∂μ = ∫ ω, Z ω ∂lam := by
    rw [← (hmp 0).map_eq, integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [(hmp 0).map_eq]; exact hZm.aestronglyMeasurable)]
  rw [hE] at hslln
  set m := ∫ ω, Z ω ∂lam with hm
  have htm := tendstoInMeasure_of_tendsto_ae (μ := μ)
    (f := fun (n : ℕ) ω => (∑ i ∈ Finset.range n, Y i ω) / n) (g := fun _ => m)
    (fun n => ((Finset.measurable_sum _ fun i _ => hYm i).div_const _).aestronglyMeasurable)
    hslln
  have h2 := htm (ENNReal.ofReal (a - m)) (ENNReal.ofReal_pos.2 (by linarith))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hmpn : MeasurePreserving (fun (ω : ℕ → Ω) (i : Fin n) => ω i) μ
      (Measure.pi (fun _ : Fin n => lam)) := by
    have hmeas : Measurable (fun (ω : ℕ → Ω) (i : Fin n) => ω i) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    refine ⟨hmeas, ?_⟩
    have h : iIndepFun (fun (i : Fin n) (ω : ℕ → Ω) => ω i) μ := by
      have h0 : iIndepFun (fun (i : ℕ) (ω : ℕ → Ω) => ω i) μ :=
        iIndepFun_infinitePi (P := fun _ : ℕ => lam) (X := fun _ x => x) (fun _ => measurable_id)
      exact h0.precomp Fin.val_injective
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      (fun i : Fin n => (measurable_pi_apply (i : ℕ)).aemeasurable)).1 h]
    congr 1
    funext i
    exact (hmp i).map_eq
  have hs : MeasurableSet {z : Fin n → Ω | (n : ℝ) * a ≤ ∑ i, Z (z i)} :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => hZm.comp (measurable_pi_apply i))
  rw [← hmpn.measure_preimage hs.nullMeasurableSet]
  refine measure_mono fun ω hω => ?_
  have h1 : (n : ℝ) * a ≤ ∑ i ∈ Finset.range n, Y i ω := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => Y i ω)]
    exact hω
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h3 : a ≤ (∑ i ∈ Finset.range n, Y i ω) / n := by
    rw [le_div_iff₀ hn', mul_comm]; exact h1
  show ENNReal.ofReal (a - m) ≤ edist ((∑ i ∈ Finset.range n, Y i ω) / n) m
  rw [edist_dist, Real.dist_eq]
  exact ENNReal.ofReal_le_ofReal (le_trans (by linarith) (le_abs_self _))

/-- tensorized change of measure. -/
lemma lintegral_pi_change {X : Type*} [MeasurableSpace X] (S Q : Measure X)
    [IsProbabilityMeasure S] [IsProbabilityMeasure Q] (w : X → ℝ≥0∞) (hw : Measurable w)
    (h : ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ x, f x * w x ∂S ≤ ∫⁻ x, f x ∂Q) (n : ℕ) :
    ∀ f : (Fin n → X) → ℝ≥0∞, Measurable f →
      ∫⁻ x, f x * ∏ i, w (x i) ∂(Measure.pi fun _ => S) ≤ ∫⁻ x, f x ∂(Measure.pi fun _ => Q) := by
  induction n with
  | zero =>
    intro f _
    have e : (Measure.pi fun _ : Fin 0 => S) = Measure.pi fun _ : Fin 0 => Q := by
      rw [Measure.pi_of_empty, Measure.pi_of_empty]
    rw [e]
    simp
  | succ n ih =>
    intro f hf
    set c : X × (Fin n → X) → (Fin (n + 1) → X) :=
      fun p => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p with hc
    have hcm : Measurable c := (MeasurableEquiv.piFinSuccAbove _ 0).symm.measurable
    have hsplit : ∀ (μ : Measure X) [IsProbabilityMeasure μ] (F : (Fin (n + 1) → X) → ℝ≥0∞),
        Measurable F → ∫⁻ x, F x ∂(Measure.pi fun _ => μ)
          = ∫⁻ a, ∫⁻ y, F (c (a, y)) ∂(Measure.pi fun _ : Fin n => μ) ∂μ := by
      intro μ _ F hF
      have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
      rw [← mp.lintegral_comp hF]
      exact lintegral_prod _ (hF.comp hcm).aemeasurable
    have hprodm : Measurable (fun x : Fin (n + 1) → X => ∏ i, w (x i)) :=
      Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply i)
    have hprodm' : Measurable (fun x : Fin n → X => ∏ i, w (x i)) :=
      Finset.measurable_prod _ fun i _ => hw.comp (measurable_pi_apply i)
    have hprod : ∀ a y, ∏ i, w (c (a, y) i) = w a * ∏ i, w (y i) := by
      intro a y
      rw [Fin.prod_univ_succ]
      simp [hc, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    rw [hsplit S (fun x => f x * ∏ i, w (x i)) (hf.mul hprodm), hsplit Q f hf]
    set G : X → ℝ≥0∞ := fun a => ∫⁻ y, f (c (a, y)) ∂(Measure.pi fun _ : Fin n => Q) with hG
    have hGm : Measurable G := (hf.comp hcm).lintegral_prod_right'
    have hfc : ∀ a, Measurable (fun y => f (c (a, y))) := fun a =>
      hf.comp (hcm.comp measurable_prodMk_left)
    refine le_trans (lintegral_mono fun a => ?_) (h G hGm)
    have e : ∀ y, f (c (a, y)) * ∏ i, w (c (a, y) i)
        = (f (c (a, y)) * ∏ i, w (y i)) * w a := by
      intro y; rw [hprod]; ring
    simp only [e]
    rw [lintegral_mul_const (w a) (f := fun y => f (c (a, y)) * ∏ i, w (y i))
      ((hfc a).mul hprodm')]
    exact mul_le_mul_left (ih _ (hfc a)) _

lemma side {X : Type*} [MeasurableSpace X] {Ω : Type*} [MeasurableSpace Ω] (ε : ℝ) (hε : 0 < ε)
    (S Q M : Measure X) [IsProbabilityMeasure S] [IsProbabilityMeasure Q] [IsProbabilityMeasure M]
    (lam : Measure Ω) [IsProbabilityMeasure lam] (u x : Ω → X) (hu : MeasurePreserving u lam S)
    (hx : MeasurePreserving x lam M) (F : Set Ω) (hF : MeasurableSet F)
    (hux : ∀ ω, ω ∉ F → x ω = u ω) (hfin : klDiv S Q ≠ ⊤) (V : ℝ)
    (hV : V = (klDiv S Q).toReal + ε * lam.real F) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ κ : Kernel (Fin n → X) Bool, IsMarkovKernel κ →
      PrivLearn.Generic.IsDP (fun z => κ z) ε → ∀ E : Set Bool,
        ENNReal.ofReal (Real.exp (-((n : ℝ) * (V + δ)))) * (outLaw κ M E - ENNReal.ofReal (1 / 4))
          ≤ outLaw κ Q E := by
  obtain ⟨hSQ, hLi⟩ := klDiv_ne_top_iff.1 hfin
  set L := llr S Q with hL
  have hLm : Measurable L := measurable_llr S Q
  set I : Ω → ℝ := F.indicator (fun _ => 1) with hI
  have hIm : Measurable I := measurable_const.indicator hF
  have hIi : Integrable I lam := (integrable_const (1 : ℝ)).indicator hF
  set Z : Ω → ℝ := fun ω => L (u ω) + ε * I ω with hZ
  have hZm : Measurable Z := (hLm.comp hu.measurable).add (hIm.const_mul _)
  have hLu : Integrable (fun ω => L (u ω)) lam := hu.integrable_comp_of_integrable hLi
  have hZi : Integrable Z lam := hLu.add (hIi.const_mul _)
  have hZint : ∫ ω, Z ω ∂lam = V := by
    rw [hZ, integral_add hLu (hIi.const_mul _), integral_const_mul, hI,
      integral_indicator_const _ hF, smul_eq_mul, mul_one, hV,
      toReal_klDiv_of_measure_eq hSQ (by simp), ← hL]
    congr 1
    rw [← hu.map_eq, integral_map hu.measurable.aemeasurable hLm.aestronglyMeasurable]
  have hlln := lln_pi lam Z hZm hZi (V + δ) (by rw [hZint]; linarith)
  have hev := hlln.eventually_le_const (u := ENNReal.ofReal (1 / 4))
    (ENNReal.ofReal_pos.2 (by norm_num))
  filter_upwards [hev] with n hbad κ hκm hκ E
  have hE : MeasurableSet E := MeasurableSet.of_discrete
  set w : X → ℝ≥0∞ := fun y => ENNReal.ofReal (Real.exp (-L y)) with hw
  have hwm : Measurable w := hLm.neg.exp.ennreal_ofReal
  have hchange : ∀ f : X → ℝ≥0∞, Measurable f → ∫⁻ y, f y * w y ∂S ≤ ∫⁻ y, f y ∂Q := by
    intro f hf
    have := lintegral_rnDeriv_mul hSQ (f := fun y => f y * w y) (hf.mul hwm).aemeasurable
    rw [← this]
    refine lintegral_mono_ae ?_
    filter_upwards [Measure.rnDeriv_lt_top S Q] with y hy
    have h1 : S.rnDeriv Q y * w y ≤ 1 := by
      by_cases h0 : S.rnDeriv Q y = 0
      · simp [h0]
      have hpos : 0 < (S.rnDeriv Q y).toReal := ENNReal.toReal_pos h0 hy.ne
      simp only [hw, hL, llr, Real.exp_neg, Real.exp_log hpos]
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_toReal hy.ne]
      exact ENNReal.mul_inv_le_one _
    calc S.rnDeriv Q y * (f y * w y) = f y * (S.rnDeriv Q y * w y) := by ring
      _ ≤ f y * 1 := mul_le_mul_right h1 _
      _ = f y := mul_one _
  set k : (Fin n → X) → ℝ≥0∞ := fun y => κ y E with hk
  have hkm : Measurable k := Kernel.measurable_coe κ hE
  have hk1 : ∀ y, k y ≤ 1 := fun y => prob_le_one
  have eQ : outLaw κ Q E = ∫⁻ y, k y ∂(Measure.pi fun _ => Q) :=
    Measure.bind_apply hE (Kernel.aemeasurable _)
  have eM : outLaw κ M E = ∫⁻ y, k y ∂(Measure.pi fun _ => M) :=
    Measure.bind_apply hE (Kernel.aemeasurable _)
  have mpu : MeasurePreserving (fun (z : Fin n → Ω) i => u (z i))
      (Measure.pi fun _ => lam) (Measure.pi fun _ => S) :=
    measurePreserving_pi _ _ fun _ => hu
  have mpx : MeasurePreserving (fun (z : Fin n → Ω) i => x (z i))
      (Measure.pi fun _ => lam) (Measure.pi fun _ => M) :=
    measurePreserving_pi _ _ fun _ => hx
  set bad : Set (Fin n → Ω) := {z | (n : ℝ) * (V + δ) ≤ ∑ i, Z (z i)} with hbd
  have hbadm : MeasurableSet bad :=
    measurableSet_le measurable_const
      (Finset.measurable_sum _ fun i _ => hZm.comp (measurable_pi_apply i))
  set e := ENNReal.ofReal (Real.exp (-((n : ℝ) * (V + δ)))) with he
  have h1 : ∫⁻ z, k (fun i => u (z i)) * ∏ i, w (u (z i)) ∂(Measure.pi fun _ : Fin n => lam)
      ≤ outLaw κ Q E := by
    rw [eQ]
    refine le_trans (le_of_eq ?_) (lintegral_pi_change S Q w hwm hchange n k hkm)
    exact mpu.lintegral_comp (hkm.mul
      (Finset.measurable_prod _ fun i _ => hwm.comp (measurable_pi_apply i)))
  have h2 : ∀ z ∈ badᶜ, e * k (fun i => x (z i))
      ≤ k (fun i => u (z i)) * ∏ i, w (u (z i)) := by
    intro z hz
    set y : Fin n → X := fun i => x (z i) with hy
    set y' : Fin n → X := fun i => u (z i) with hy'
    set m := {i : Fin n | y i ≠ y' i}.ncard with hm
    have hmle : (m : ℝ) ≤ ∑ i, I (z i) := by
      classical
      have : m = (Finset.univ.filter fun i => y i ≠ y' i).card := by
        rw [hm, ← Set.ncard_coe_finset]; congr 1; ext; simp
      rw [this, Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h
      · have : z i ∈ F := by
          by_contra hc
          exact h (hux _ hc)
        simp [hI, this]
      · exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hgp : k y ≤ ENNReal.ofReal (Real.exp (m * ε)) * k y' :=
      (lemma_B_1 (fun z => κ z) ε hε hκ m y y' hm.ge).1 E hE
    have hprod : ∏ i, w (u (z i)) = ENNReal.ofReal (Real.exp (-∑ i, L (u (z i)))) := by
      rw [← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    have hsum : ∑ i, Z (z i) = ∑ i, L (u (z i)) + ε * ∑ i, I (z i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    have hz' : ∑ i, Z (z i) < (n : ℝ) * (V + δ) := not_le.1 hz
    have hreal : Real.exp (-((n : ℝ) * (V + δ))) * Real.exp (m * ε)
        ≤ Real.exp (-∑ i, L (u (z i))) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_left hmle hε.le
      linarith
    rw [hprod]
    calc e * k y ≤ e * (ENNReal.ofReal (Real.exp (m * ε)) * k y') := mul_le_mul_right hgp _
      _ = ENNReal.ofReal (Real.exp (-((n : ℝ) * (V + δ))) * Real.exp (m * ε)) * k y' := by
          rw [← mul_assoc, he, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      _ ≤ ENNReal.ofReal (Real.exp (-∑ i, L (u (z i)))) * k y' :=
          mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) _
      _ = k y' * ENNReal.ofReal (Real.exp (-∑ i, L (u (z i)))) := mul_comm _ _
  have hkxm : Measurable (fun z : Fin n → Ω => k (fun i => x (z i))) := hkm.comp mpx.measurable
  have h3 : outLaw κ M E - ENNReal.ofReal (1 / 4)
      ≤ ∫⁻ z in badᶜ, k (fun i => x (z i)) ∂(Measure.pi fun _ : Fin n => lam) := by
    rw [tsub_le_iff_right, eM, ← mpx.lintegral_comp hkm,
      ← lintegral_add_compl (fun z : Fin n → Ω => k (fun i => x (z i))) hbadm, add_comm]
    refine add_le_add le_rfl (le_trans ?_ hbad)
    calc ∫⁻ z in bad, k (fun i => x (z i)) ∂(Measure.pi fun _ : Fin n => lam)
        ≤ ∫⁻ _ in bad, 1 ∂(Measure.pi fun _ : Fin n => lam) := lintegral_mono fun _ => hk1 _
      _ = _ := setLIntegral_one _
  calc e * (outLaw κ M E - ENNReal.ofReal (1 / 4))
      ≤ e * ∫⁻ z in badᶜ, k (fun i => x (z i)) ∂(Measure.pi fun _ : Fin n => lam) :=
        mul_le_mul_right h3 _
    _ = ∫⁻ z in badᶜ, e * k (fun i => x (z i)) ∂(Measure.pi fun _ : Fin n => lam) :=
        (lintegral_const_mul e hkxm).symm
    _ ≤ ∫⁻ z in badᶜ, k (fun i => u (z i)) * ∏ i, w (u (z i))
          ∂(Measure.pi fun _ : Fin n => lam) := setLIntegral_mono' hbadm.compl h2
    _ ≤ ∫⁻ z, k (fun i => u (z i)) * ∏ i, w (u (z i)) ∂(Measure.pi fun _ : Fin n => lam) :=
        setLIntegral_le_lintegral _ _
    _ ≤ outLaw κ Q E := h1

lemma limsup_of_risk (r : ℕ → ℝ≥0∞) (V c : ℝ) (hc : 0 < c)
    (h : ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (c * Real.exp (-((n : ℝ) * V))) ≤ r n) :
    limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * -ENNReal.log (r n)) atTop ≤ (V : EReal) := by
  have ht : Tendsto (fun n : ℕ => (((V - Real.log c * (n : ℝ)⁻¹ : ℝ)) : EReal)) atTop
      (𝓝 (V : EReal)) := by
    refine EReal.tendsto_coe.2 ?_
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.const_mul (Real.log c)).const_sub V
  rw [← ht.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [h, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have h1 := ENNReal.log_monotone hn
  rw [ENNReal.log_ofReal_of_pos (mul_pos hc (Real.exp_pos _)),
    Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
  have h2 := EReal.neg_le_neg_iff.2 h1
  rw [← EReal.coe_neg] at h2
  refine (mul_le_mul_of_nonneg_left h2 (EReal.coe_nonneg.2 (by positivity))).trans_eq ?_
  rw [← EReal.coe_mul, EReal.coe_eq_coe_iff]
  field_simp
  ring

end PrivBayesTest.Dev.KL

namespace PrivBayesTest

open PrivBayesTest.Dev.KL

theorem chk_lemma_3_2 {X : Type*} [MeasurableSpace X] (ε : ℝ) (hε : 0 < ε) (P Q : Measure X)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (π₀ π₁ : ℝ) (hπ₀ : 0 < π₀) (hπ₁ : 0 < π₁) (hπ : π₀ + π₁ = 1)
    (κ : ∀ n : ℕ, Kernel (Fin n → X) Bool) (hκm : ∀ n, IsMarkovKernel (κ n))
    (hκ : ∀ n, PrivLearn.Generic.IsDP (fun z => κ n z) ε) :
    limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal) * -ENNReal.log (bayesRisk P Q π₀ π₁ (κ n))) atTop ≤
      privChernoff ε P Q := by
  rw [(theorem_1_3 ε hε P Q).1]
  set c := min π₀ π₁ with hc
  have hc0 : 0 < c := lt_min hπ₀ hπ₁
  -- one of the two outputs has probability at least 1/2
  have hhalf : ∀ (n : ℕ) (M : Measure X) [IsProbabilityMeasure M],
      ENNReal.ofReal (1 / 2) ≤ outLaw (κ n) M {false}
        ∨ ENNReal.ofReal (1 / 2) ≤ outLaw (κ n) M {true} := by
    intro n M _
    haveI := hκm n
    have : IsProbabilityMeasure (outLaw (κ n) M) := by unfold outLaw; infer_instance
    have hsum : outLaw (κ n) M {false} + outLaw (κ n) M {true} = 1 := by
      have hc : ({true} : Set Bool) = {false}ᶜ := by
        ext b; cases b <;> simp
      rw [hc, measure_add_measure_compl (MeasurableSet.of_discrete), measure_univ]
    by_contra h
    rw [not_or, not_le, not_le] at h
    have := ENNReal.add_lt_add h.1 h.2
    rw [hsum, ← ENNReal.ofReal_add (by norm_num) (by norm_num)] at this
    norm_num at this
  have hrisk : ∀ (n : ℕ) (d : ℝ≥0∞),
      (d ≤ outLaw (κ n) P {false} ∨ d ≤ outLaw (κ n) Q {true}) →
      ENNReal.ofReal c * d ≤ bayesRisk P Q π₀ π₁ (κ n) := by
    intro n d h
    unfold bayesRisk
    rcases h with h | h
    · exact le_add_right (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_left _ _)) h)
    · exact le_add_left (mul_le_mul' (ENNReal.ofReal_le_ofReal (min_le_right _ _)) h)
  by_cases hPQ : P = Q
  · subst hPQ
    have h0 : ((0 : ℝ) : EReal) ≤ klTvValue ε P P := by
      unfold klTvValue
      refine le_iSup₂_of_le (1 / 2 : ℝ) ⟨by norm_num, by norm_num⟩ ?_
      simpa using EReal.coe_ennreal_nonneg (klTvInf ε P P (1 / 2))
    refine le_trans ?_ h0
    refine limsup_of_risk _ 0 (c * (1 / 2)) (by positivity) (Eventually.of_forall fun n => ?_)
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
    rw [ENNReal.ofReal_mul hc0.le]
    exact hrisk n _ (hhalf n P)
  obtain ⟨-, -, α₀, -, R₀, S₀, hR, hS, -, -, τ, hτ, -, heq, hval⟩ := corollary_C_2 ε hε P Q hPQ
  set R : Measure X := (R₀ : Measure X) with hRd
  set S : Measure X := (S₀ : Measure X) with hSd
  set W := FoundationsRL.DECLower.tvDist R S with hW
  have hW0 : 0 ≤ W := tvDist_nonneg' _ _
  have hRfin : klDiv R P ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR
  have hSfin : klDiv S Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
  have hτ0 : 0 ≤ τ := hτ.1
  have hτ1 : 0 ≤ 1 - τ := by linarith [hτ.2]
  have a1 : 0 ≤ τ * ε * W := mul_nonneg (mul_nonneg hτ0 hε.le) hW0
  have a2 : 0 ≤ (1 - τ) * ε * W := mul_nonneg (mul_nonneg hτ1 hε.le) hW0
  set V := (klDiv R P).toReal + τ * ε * W with hVd
  have hV2 : V = (klDiv S Q).toReal + (1 - τ) * ε * W := by
    have := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_add hRfin ENNReal.ofReal_ne_top,
      ENNReal.toReal_add hSfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal a1,
      ENNReal.toReal_ofReal a2] at this
    exact this
  have hVval : klTvValue ε P Q = (V : EReal) := by
    rw [← hval]
    have : klDiv R P + ENNReal.ofReal (τ * ε * W) = ENNReal.ofReal V := by
      rw [hVd, ENNReal.ofReal_add ENNReal.toReal_nonneg a1, ENNReal.ofReal_toReal hRfin]
    rw [this, EReal.coe_ennreal_ofReal, max_eq_left (add_nonneg ENNReal.toReal_nonneg a1)]
  rw [hVval]
  -- coupling and coin
  obtain ⟨γ, hγ, hfst, hsnd, hflag⟩ := exists_coupling R S
  rw [← hW] at hflag
  set ν : Measure Bool := ENNReal.ofReal τ • Measure.dirac true
    + ENNReal.ofReal (1 - τ) • Measure.dirac false with hν
  have hνp : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hτ0 hτ1]
    simp⟩
  have hνt : ν.real {true} = τ := by
    rw [measureReal_def, hν]
    simp [ENNReal.toReal_ofReal hτ0]
  have hνf : ν.real {false} = 1 - τ := by
    rw [measureReal_def, hν]
    simp [ENNReal.toReal_ofReal hτ1]
  set lam := γ.prod ν with hlam
  set x : (X ⊕ X × X) × Bool → X := fun ω => if ω.2 = true then csnd ω.1 else cfst ω.1 with hx
  have hxm : Measurable x :=
    Measurable.ite (measurable_snd (measurableSet_singleton true))
      (measurable_csnd.comp measurable_fst) (measurable_cfst.comp measurable_fst)
  set M : Measure X := ENNReal.ofReal τ • S + ENNReal.ofReal (1 - τ) • R with hM
  have hMp : IsProbabilityMeasure M := ⟨by
    rw [hM, Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ,
      measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add hτ0 hτ1]
    simp⟩
  have mpx : MeasurePreserving x lam M := by
    refine ⟨hxm, ?_⟩
    rw [hlam, hν, Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right,
      Measure.prod_dirac, Measure.prod_dirac, Measure.map_add _ _ hxm, Measure.map_smul,
      Measure.map_smul, Measure.map_map hxm measurable_prodMk_right,
      Measure.map_map hxm measurable_prodMk_right]
    have e1 : (x ∘ fun ω => (ω, true)) = csnd := by
      funext ω; simp [hx]
    have e2 : (x ∘ fun ω => (ω, false)) = cfst := by
      funext ω; simp [hx]
    rw [e1, e2, hfst, hsnd]
  have mpfst : MeasurePreserving (Prod.fst : (X ⊕ X × X) × Bool → _) lam γ :=
    measurePreserving_fst
  have mpr : MeasurePreserving (fun ω : (X ⊕ X × X) × Bool => cfst ω.1) lam R :=
    (show MeasurePreserving cfst γ R from ⟨measurable_cfst, hfst⟩).comp mpfst
  have mps : MeasurePreserving (fun ω : (X ⊕ X × X) × Bool => csnd ω.1) lam S :=
    (show MeasurePreserving csnd γ S from ⟨measurable_csnd, hsnd⟩).comp mpfst
  have hFm : ∀ b : Bool, MeasurableSet ((cflag : Set (X ⊕ X × X)) ×ˢ ({b} : Set Bool)) := fun b =>
    measurableSet_cflag.prod (measurableSet_singleton b)
  have hFr : ∀ b : Bool, lam.real ((cflag : Set (X ⊕ X × X)) ×ˢ ({b} : Set Bool))
      = W * ν.real {b} := by
    intro b
    rw [hlam, measureReal_prod_prod, hflag]
  have huxP : ∀ ω : (X ⊕ X × X) × Bool, ω ∉ (cflag : Set (X ⊕ X × X)) ×ˢ ({true} : Set Bool) →
      x ω = cfst ω.1 := by
    rintro ⟨ω, b⟩ h
    cases b
    · simp [hx]
    · have : ω ∉ cflag := fun hc => h ⟨hc, rfl⟩
      simp [hx, ceq_of_notMem ω this]
  have huxQ : ∀ ω : (X ⊕ X × X) × Bool, ω ∉ (cflag : Set (X ⊕ X × X)) ×ˢ ({false} : Set Bool) →
      x ω = csnd ω.1 := by
    rintro ⟨ω, b⟩ h
    cases b
    · have : ω ∉ cflag := fun hc => h ⟨hc, rfl⟩
      simp [hx, ceq_of_notMem ω this]
    · simp [hx]
  have main : ∀ δ : ℝ, 0 < δ →
      limsup (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : EReal)
        * -ENNReal.log (bayesRisk P Q π₀ π₁ (κ n))) atTop ≤ ((V + δ : ℝ) : EReal) := by
    intro δ hδ
    have sP := side ε hε R P M lam _ x mpr mpx _ (hFm true) huxP hRfin V
      (by rw [hFr, hνt, hVd]; ring) δ hδ
    have sQ := side ε hε S Q M lam _ x mps mpx _ (hFm false) huxQ hSfin V
      (by rw [hFr, hνf, hV2]; ring) δ hδ
    refine limsup_of_risk _ (V + δ) (c * (1 / 4)) (by positivity) ?_
    filter_upwards [sP, sQ] with n hP hQ
    have hq : ∀ E : Set Bool, ENNReal.ofReal (1 / 2) ≤ outLaw (κ n) M E →
        ENNReal.ofReal (1 / 4) ≤ outLaw (κ n) M E - ENNReal.ofReal (1 / 4) := by
      intro E h
      refine ENNReal.le_sub_of_add_le_left ENNReal.ofReal_ne_top (le_trans (le_of_eq ?_) h)
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    set e := ENNReal.ofReal (Real.exp (-((n : ℝ) * (V + δ)))) with he
    have hfin : ENNReal.ofReal (c * (1 / 4) * Real.exp (-((n : ℝ) * (V + δ))))
        = ENNReal.ofReal c * (e * ENNReal.ofReal (1 / 4)) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hc0.le, he]; ring
    rw [hfin]
    refine hrisk n _ ?_
    rcases hhalf n M with h | h
    · exact Or.inl ((mul_le_mul_right (hq _ h) e).trans (hP (κ n) (hκm n) (hκ n) {false}))
    · exact Or.inr ((mul_le_mul_right (hq _ h) e).trans (hQ (κ n) (hκm n) (hκ n) {true}))
  have ht : Tendsto (fun δ : ℝ => ((V + δ : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (V : EReal)) := by
    refine EReal.tendsto_coe.2 (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add V
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun δ hδ => main δ hδ)

end PrivBayesTest
end

theorem solution : type_of% @PrivBayesTest.chk_lemma_3_2 := @PrivBayesTest.chk_lemma_3_2

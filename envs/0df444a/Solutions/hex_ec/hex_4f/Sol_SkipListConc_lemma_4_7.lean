-- Prove2me | solution 1 for SkipListConc.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T05:16:55.161599+00:00
-- url     : https://prove2.me/submissions/1694748b-6152-412d-8974-bf62fd62622d

import Mathlib
import Definitions.hex_73.hex_d5.Def_SkipListConc_IsPromotionNoise
import Definitions.hex_5f.hex_9a.Def_SkipListConc_vertCost
import Definitions.hex_36.hex_fa.Def_SkipListConc_phiBench
import Theorems.hex_77.hex_dc.Thm_SkipListConc_lemma_4_6

section
open MeasureTheory ProbabilityTheory

namespace SkipListConc.Dev.L47

open SkipListConc

lemma exp_mul_le (t y a : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (t * y) ≤ Real.exp (t * a) * (1 - t) + Real.exp (t * a - a) * t * Real.exp y := by
  have h1 : Real.exp (t * (y - a)) = Real.exp (y - a) ^ t := by
    rw [mul_comm, Real.exp_mul]
  have h2 : Real.exp (y - a) ^ t ≤ 1 + t * (Real.exp (y - a) - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := Real.exp (y - a) - 1)
      (by linarith [Real.exp_pos (y - a)]) ht0 ht1
    simpa using this
  have h3 : Real.exp (t * y) = Real.exp (t * a) * Real.exp (t * (y - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (y - a) = Real.exp y * Real.exp (-a) := by
    rw [sub_eq_add_neg, Real.exp_add]
  have h5 : Real.exp (t * a - a) = Real.exp (t * a) * Real.exp (-a) := by
    rw [sub_eq_add_neg, Real.exp_add]
  rw [h3, h1]
  calc Real.exp (t * a) * Real.exp (y - a) ^ t
      ≤ Real.exp (t * a) * (1 + t * (Real.exp (y - a) - 1)) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = Real.exp (t * a) * (1 - t) + Real.exp (t * a - a) * t * Real.exp y := by
        rw [h5, h4]; ring

lemma moment_scale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : Measurable Y) (t a : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P ≤ ENNReal.ofReal (Real.exp a)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P ≤ ENNReal.ofReal (Real.exp (t * a)) := by
  have hpt : ∀ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ≤
      ENNReal.ofReal (Real.exp (t * a) * (1 - t)) +
        ENNReal.ofReal (Real.exp (t * a - a) * t) * ENNReal.ofReal (Real.exp (Y ω)) := by
    intro ω
    have h1 := exp_mul_le t (Y ω) a ht0 ht1
    have hn1 : 0 ≤ Real.exp (t * a) * (1 - t) :=
      mul_nonneg (Real.exp_pos _).le (by linarith)
    have hn2 : 0 ≤ Real.exp (t * a - a) * t := mul_nonneg (Real.exp_pos _).le ht0
    rw [← ENNReal.ofReal_mul hn2, ← ENNReal.ofReal_add hn1 (mul_nonneg hn2 (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hm : Measurable (fun ω => ENNReal.ofReal (Real.exp (Y ω))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hY)
  have hn1 : 0 ≤ Real.exp (t * a) * (1 - t) :=
    mul_nonneg (Real.exp_pos _).le (by linarith)
  have hn2 : 0 ≤ Real.exp (t * a - a) * t := mul_nonneg (Real.exp_pos _).le ht0
  calc ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Y ω)) ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (t * a) * (1 - t)) +
        ENNReal.ofReal (Real.exp (t * a - a) * t) * ENNReal.ofReal (Real.exp (Y ω))) ∂P :=
        lintegral_mono hpt
    _ = ENNReal.ofReal (Real.exp (t * a) * (1 - t)) +
        ENNReal.ofReal (Real.exp (t * a - a) * t) * ∫⁻ ω, ENNReal.ofReal (Real.exp (Y ω)) ∂P := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ hm]
    _ ≤ ENNReal.ofReal (Real.exp (t * a) * (1 - t)) +
        ENNReal.ofReal (Real.exp (t * a - a) * t) * ENNReal.ofReal (Real.exp a) :=
        add_le_add le_rfl (mul_le_mul_right h _)
    _ = ENNReal.ofReal (Real.exp (t * a)) := by
        rw [← ENNReal.ofReal_mul hn2, ← ENNReal.ofReal_add hn1 (mul_nonneg hn2 (Real.exp_pos _).le)]
        congr 1
        have : Real.exp (t * a - a) * Real.exp a = Real.exp (t * a) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (t * a) * (1 - t) + Real.exp (t * a - a) * t * Real.exp a
            = Real.exp (t * a) * (1 - t) + t * (Real.exp (t * a - a) * Real.exp a) := by ring
          _ = Real.exp (t * a) := by rw [this]; ring


lemma meas_eval {Ω : Type*} {m : MeasurableSpace Ω} {K : ℕ} (J : Ω → ℕ → Fin K) (h : Ω → ℕ)
    (hJ : Measurable J) (hh : Measurable h) : Measurable (fun ω => J ω (h ω)) := by
  have : Measurable (fun q : Ω × ℕ => J q.1 q.2) := by
    refine measurable_from_prod_countable_left (fun n => ?_)
    exact (measurable_pi_apply n).comp hJ
  exact this.comp (measurable_id.prodMk hh)

lemma height_meas (p : ℝ) {K : ℕ} {α Ω : Type*} {m : MeasurableSpace Ω}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (hξ : ∀ j, Measurable (ξ (x, j))) :
    ∀ j, Measurable (height p ξ x j) := by
  have hU : ∀ j, Measurable (fun ω => (ξ (x, j) ω).1) := fun j => measurable_fst.comp (hξ j)
  have hJ : ∀ j, Measurable (fun ω => (ξ (x, j) ω).2.1) :=
    fun j => (measurable_fst.comp measurable_snd).comp (hξ j)
  have hG : ∀ j, Measurable (fun ω => (ξ (x, j) ω).2.2) :=
    fun j => (measurable_snd.comp measurable_snd).comp (hξ j)
  have hfin : ∀ {n : ℕ} (g : Ω → Fin n), Measurable g → Measurable (fun ω => ((g ω : Fin n) : ℕ)) :=
    fun g hg => (measurable_of_countable (fun i : Fin _ => (i : ℕ))).comp hg
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    match j, ih with
    | 0, _ => exact measurable_const
    | 1, _ =>
      have : Measurable (fun ω => (ξ (x, 1) ω).2.1 0) := (measurable_pi_apply 0).comp (hJ 1)
      exact ((hfin _ this).add_const 1).add (hG 1)
    | j + 2, ih =>
      have h1 := ih (j + 1) (by omega)
      have hc : MeasurableSet {ω | (ξ (x, j + 2) ω).1 ≤ p ^ height p ξ x (j + 1) ω} :=
        measurableSet_le (hU (j + 2))
          ((measurable_from_nat (f := fun n : ℕ => p ^ n)).comp h1)
      have hev := meas_eval (fun ω => (ξ (x, j + 2) ω).2.1) _ (hJ (j + 2)) h1
      have : Measurable (fun ω => height p ξ x (j + 1) ω +
          (((ξ (x, j + 2) ω).2.1 (height p ξ x (j + 1) ω) : ℕ) + 1) + (ξ (x, j + 2) ω).2.2) :=
        (h1.add ((hfin _ hev).add_const 1)).add (hG (j + 2))
      exact Measurable.ite hc this h1

lemma dVert_meas (p : ℝ) {K : ℕ} {α Ω : Type*} {m : MeasurableSpace Ω}
    (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ) (x : α) (hξ : ∀ j, Measurable (ξ (x, j)))
    (f L : ℕ) : Measurable (dVert p ξ x f L) := by
  unfold dVert
  refine Finset.measurable_sum _ fun j _ => ?_
  exact (measurable_from_nat (f := fun n : ℕ => L + 1 - n)).comp (height_meas p ξ x hξ j)


/-- the σ-algebra generated by the coordinates in `S` -/
noncomputable def Msub {Ω β : Type*} [MeasurableSpace β] {ι : Type*} (ξ : ι → Ω → β) (S : Set ι) :
    MeasurableSpace Ω :=
  ⨆ i ∈ S, MeasurableSpace.comap (ξ i) inferInstance

lemma Msub_le {Ω β : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace β] {ι : Type*}
    (ξ : ι → Ω → β) (hmeas : ∀ i, Measurable (ξ i)) (S : Set ι) : Msub ξ S ≤ mΩ :=
  iSup₂_le fun i _ => (hmeas i).comap_le

lemma Msub_mono {Ω β : Type*} [MeasurableSpace β] {ι : Type*}
    (ξ : ι → Ω → β) {S T : Set ι} (h : S ⊆ T) : Msub ξ S ≤ Msub ξ T :=
  biSup_mono h

lemma meas_prod {Ω ι : Type*} {m : MeasurableSpace Ω} (s : Finset ι) (Y : ι → Ω → ENNReal)
    (h : ∀ i ∈ s, Measurable (Y i)) : Measurable (fun ω => ∏ x ∈ s, Y x ω) :=
  Finset.measurable_prod _ h

lemma prod_lintegral_groups {Ω α β : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] [DecidableEq α] [MeasurableSpace β]
    (ξ : α × ℕ → Ω → β) (hmeas : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ P)
    (Y : α → Ω → ENNReal) (hY : ∀ x, Measurable[Msub ξ {i | i.1 = x}] (Y x))
    (s : Finset α) :
    ∫⁻ ω, ∏ x ∈ s, Y x ω ∂P = ∏ x ∈ s, ∫⁻ ω, Y x ω ∂P := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    have hYa : Measurable (Y a) := (hY a).mono (Msub_le ξ hmeas _) le_rfl
    have hs : ∀ x ∈ s, Measurable[Msub ξ {i | i.1 ∈ s}] (Y x) := fun x hx =>
      (hY x).mono (Msub_mono ξ (fun i hi => by simp only [Set.mem_setOf_eq] at hi ⊢; rw [hi]; exact hx))
        le_rfl
    have hprod : Measurable[Msub ξ {i | i.1 ∈ s}] (fun ω => ∏ x ∈ s, Y x ω) :=
      meas_prod (m := Msub ξ {i | i.1 ∈ s}) s Y (fun x hx => hs x hx)
    have hprod' : Measurable (fun ω => ∏ x ∈ s, Y x ω) := hprod.mono (Msub_le ξ hmeas _) le_rfl
    have hdisj : Disjoint {i : α × ℕ | i.1 = a} {i : α × ℕ | i.1 ∈ s} := by
      rw [Set.disjoint_left]
      intro i h1 h2
      simp only [Set.mem_setOf_eq] at h1 h2
      exact ha (h1 ▸ h2)
    have hI := indep_iSup_of_disjoint (m := fun i => MeasurableSpace.comap (ξ i) inferInstance)
      (fun i => (hmeas i).comap_le) hind hdisj
    have hIF : IndepFun (Y a) (fun ω => ∏ x ∈ s, Y x ω) P := by
      refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hI ?_) ?_
      · exact (hY a).comap_le
      · exact hprod.comap_le
    rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun'' hYa.aemeasurable hprod'.aemeasurable hIF, ih]

end SkipListConc.Dev.L47

namespace SkipListConc

open SkipListConc.Dev.L47 in
theorem chk_lemma_4_7 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧
      ∀ (K : ℕ), 1 ≤ K → ∀ {α : Type} [DecidableEq α] (σ : List α) {Ω : Type}
        [MeasurableSpace Ω] (P : Measure Ω) (μJ : Measure (ℕ → Fin K))
        (ξ : α × ℕ → Ω → ℝ × (ℕ → Fin K) × ℕ),
        IsPromotionNoise p K μJ P ξ → ∀ L : ℕ, 1 ≤ L → ∀ u : ℝ, 0 ≤ u →
          P {ω | C' * phiBench p σ L + (σ.length : ℝ) / c * u < (vertCost p ξ σ L ω : ℝ)} ≤
            ENNReal.ofReal (Real.exp (-u)) := by
  obtain ⟨θ, C, hθ, hC, h46⟩ := lemma_4_6 p hp0 hp1
  refine ⟨θ, C / θ, hθ, div_pos hC hθ, ?_⟩
  intro K hK α _ σ Ω _ P μJ ξ hξ L hL u hu
  haveI := hξ.isProbabilityMeasure
  by_cases hF : σ.length = 0
  · have hσ : σ = [] := List.length_eq_zero_iff.1 hF
    subst hσ
    have : {ω | C / θ * phiBench p ([] : List α) L + (([] : List α).length : ℝ) / θ * u <
        (vertCost p ξ [] L ω : ℝ)} = ∅ := by
      ext ω
      simp [phiBench, vertCost]
    rw [this]; simp
  · have hFpos : (0 : ℝ) < σ.length := by exact_mod_cast Nat.pos_of_ne_zero hF
    set F : ℝ := (σ.length : ℝ) with hFdef
    set T := σ.toFinset with hT
    have hcount_sum : ∑ x ∈ T, ((σ.count x : ℕ) : ℝ) = F := by
      rw [hFdef, ← List.sum_toFinset_count_eq_length]; push_cast; rfl
    have hcount_pos : ∀ x ∈ T, 1 ≤ σ.count x := fun x hx =>
      List.count_pos_iff.2 (List.mem_toFinset.1 hx)
    have hcount_le : ∀ x ∈ T, ((σ.count x : ℕ) : ℝ) ≤ F := by
      intro x hx
      rw [← hcount_sum]
      exact Finset.single_le_sum (f := fun x => ((σ.count x : ℕ) : ℝ))
        (fun y _ => Nat.cast_nonneg _) hx
    set Φ := phiBench p σ L with hΦ
    set a : ℝ := C * Φ / F with ha
    -- per-item bound
    have hY : ∀ x, Measurable[Msub ξ {i | i.1 = x}]
        (fun ω => ENNReal.ofReal (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F))) := by
      intro x
      have hξx : ∀ j, Measurable[Msub ξ {i | i.1 = x}] (ξ (x, j)) := fun j =>
        Measurable.mono (comap_measurable (ξ (x, j)))
          (le_iSup₂ (f := fun (i : α × ℕ) (_ : i ∈ {i : α × ℕ | i.1 = x}) =>
            MeasurableSpace.comap (ξ i) inferInstance) (x, j) rfl) le_rfl
      have hd := dVert_meas (m := Msub ξ {i | i.1 = x}) p ξ x hξx (σ.count x) L
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hd).const_mul θ |>.div_const F))
    have hitem : ∀ x ∈ T, ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F)) ∂P ≤
        ENNReal.ofReal (Real.exp (((σ.count x : ℕ) : ℝ) / F *
          (C * (1 + max ((L : ℝ) - Real.logb (1 / p) ((σ.count x : ℕ) : ℝ)) 0)))) := by
      intro x hx
      have hf1 := hcount_pos x hx
      have hf0 : (0 : ℝ) < ((σ.count x : ℕ) : ℝ) := by exact_mod_cast hf1
      have hξx : ∀ j, Measurable (ξ (x, j)) := fun j => hξ.measurable _
      have hd := dVert_meas p ξ x hξx (σ.count x) L
      have hY' : Measurable (fun ω => θ * (dVert p ξ x (σ.count x) L ω : ℝ) / ((σ.count x : ℕ) : ℝ)) :=
        (((measurable_from_nat (f := fun n : ℕ => (n : ℝ))).comp hd).const_mul θ).div_const _
      have h1 := h46 K hK P μJ ξ hξ x (σ.count x) L hf1 hL
      have h2 := moment_scale P _ hY' (((σ.count x : ℕ) : ℝ) / F) _
        (div_nonneg hf0.le hFpos.le) ((div_le_one hFpos).2 (hcount_le x hx)) h1
      refine le_trans (le_of_eq (lintegral_congr fun ω => ?_)) h2
      congr 2
      field_simp
    have hprodeq : ∀ ω, ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F)) =
        ∏ x ∈ T, ENNReal.ofReal (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F)) := by
      intro ω
      have : θ * (vertCost p ξ σ L ω : ℝ) / F =
          ∑ x ∈ T, θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F := by
        unfold vertCost
        rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
      rw [this, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun x _ => (Real.exp_pos _).le)]
    have hYm : ∀ x, Measurable
        (fun ω => ENNReal.ofReal (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F))) :=
      fun x => (hY x).mono (Msub_le ξ hξ.measurable _) le_rfl
    have hmC : Measurable (fun ω => ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F))) := by
      have : (fun ω => ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F))) =
          fun ω => ∏ x ∈ T, ENNReal.ofReal (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F)) :=
        funext hprodeq
      rw [this]
      exact meas_prod T _ (fun x _ => hYm x)
    have hmg : ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F)) ∂P ≤
        ENNReal.ofReal (Real.exp a) := by
      calc _ = ∫⁻ ω, ∏ x ∈ T, ENNReal.ofReal
            (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F)) ∂P :=
            lintegral_congr hprodeq
        _ = ∏ x ∈ T, ∫⁻ ω, ENNReal.ofReal
            (Real.exp (θ * (dVert p ξ x (σ.count x) L ω : ℝ) / F)) ∂P :=
            prod_lintegral_groups P ξ hξ.measurable hξ.indep _ hY T
        _ ≤ ∏ x ∈ T, ENNReal.ofReal (Real.exp (((σ.count x : ℕ) : ℝ) / F *
          (C * (1 + max ((L : ℝ) - Real.logb (1 / p) ((σ.count x : ℕ) : ℝ)) 0)))) :=
            Finset.prod_le_prod' hitem
        _ = ENNReal.ofReal (Real.exp a) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun x _ => (Real.exp_pos _).le), ← Real.exp_sum]
            congr 2
            rw [ha, hΦ]
            unfold phiBench
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
    -- Markov
    have hsub : {ω | C / θ * Φ + F / θ * u < (vertCost p ξ σ L ω : ℝ)} ⊆
        {ω | ENNReal.ofReal (Real.exp (a + u)) ≤
          ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F))} := by
      intro ω hω
      simp only [Set.mem_setOf_eq] at hω ⊢
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.2
      have h1 : θ * (C / θ * Φ + F / θ * u) < θ * (vertCost p ξ σ L ω : ℝ) :=
        mul_lt_mul_of_pos_left hω hθ
      have h2 : θ * (C / θ * Φ + F / θ * u) = C * Φ + F * u := by field_simp
      rw [h2] at h1
      have h3 : a + u = (C * Φ + F * u) / F := by rw [ha]; field_simp
      rw [h3]
      exact div_le_div_of_nonneg_right h1.le hFpos.le
    have hmk := mul_meas_ge_le_lintegral₀ (μ := P) hmC.aemeasurable (ENNReal.ofReal (Real.exp (a + u)))
    have hε0 : ENNReal.ofReal (Real.exp (a + u)) ≠ 0 := by simpa using Real.exp_pos _
    have hεtop : ENNReal.ofReal (Real.exp (a + u)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hid : ENNReal.ofReal (Real.exp (a + u)) * ENNReal.ofReal (Real.exp (-u)) =
        ENNReal.ofReal (Real.exp a) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2; ring
    have h4 : ENNReal.ofReal (Real.exp (a + u)) * P {ω | ENNReal.ofReal (Real.exp (a + u)) ≤
        ENNReal.ofReal (Real.exp (θ * (vertCost p ξ σ L ω : ℝ) / F))} ≤
        ENNReal.ofReal (Real.exp (a + u)) * ENNReal.ofReal (Real.exp (-u)) :=
      hmk.trans (hmg.trans (le_of_eq hid.symm))
    exact (measure_mono hsub).trans ((ENNReal.mul_le_mul_iff_right hε0 hεtop).1 h4)

end SkipListConc
end

theorem solution : type_of% @SkipListConc.chk_lemma_4_7 := @SkipListConc.chk_lemma_4_7

-- Prove2me | solution 1 for OfflinePolicyLearning.Regret.oracle_uniform_concentration_Op
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:04:26.264285+00:00
-- url     : https://prove2.me/submissions/01cf9548-4180-4857-bea1-9d9f089154d6

import Mathlib
import Definitions.hex_86.hex_a1.Def_OfflinePolicyLearning_Regret_Hamming
import Definitions.hex_f6.hex_b9.Def_OfflinePolicyLearning_Regret_Setting
import Theorems.hex_12.hex_4e.Thm_OfflinePolicyLearning_Regret_eq48_oracle_value_unbiased
import Theorems.hex_a5.hex_fe.Thm_OfflinePolicyLearning_Regret_uniform_pair_tail_bound


-- ===== from Model.lean =====
section
/-! Model facts (adapted from the accepted sketch of `theorem3_caipwl_regret_Op`). -/

open MeasureTheory ProbabilityTheory Filter Topology
open OfflinePolicyLearning.Regret

theorem opl_entropyIntegral_ne_top {X : Type*} {d : ℕ} (Pol : Set (X → Fin d))
    (Cc Dc ω : ℝ) (hCc : 0 < Cc) (hDc : 0 < Dc) (hω : 0 < ω) (hω' : ω < 1 / 2)
    (h3 : ∀ ε : ℝ, 0 < ε → ε < 1 → hammingCoverNum ε Pol ≠ ⊤ ∧
      ((hammingCoverNum ε Pol).toNat : ℝ) ≤ Cc * Real.exp (Dc * (1 / ε) ^ ω)) :
    entropyIntegral Pol ≠ ⊤ := by
  set A : ℝ := 1 + |Real.log Cc| with hA
  set g : ℝ → ℝ := fun ε => A + Dc * ε ^ (-(2 * ω)) with hg
  have hgint : IntegrableOn g (Set.Ioo (0 : ℝ) 1) := by
    have h1 : IntegrableOn (fun ε : ℝ => ε ^ (-(2 * ω))) (Set.Ioo (0 : ℝ) 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).2 (by linarith)
    have h2 : IntegrableOn (fun _ : ℝ => A) (Set.Ioo (0 : ℝ) 1) := by
      refine integrableOn_const ?_
      simp
    exact h2.add (h1.const_mul Dc)
  have hbound : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (if hammingCoverNum (ε ^ 2) Pol = ⊤ then (⊤ : ENNReal)
        else ENNReal.ofReal (Real.sqrt (Real.log ((hammingCoverNum (ε ^ 2) Pol).toNat : ℝ))))
        ≤ ENNReal.ofReal (g ε) := by
    rintro ε ⟨hε0, hε1⟩
    have hε2 : 0 < ε ^ 2 := by positivity
    have hε2' : ε ^ 2 < 1 := by nlinarith
    obtain ⟨hne, hle⟩ := h3 (ε ^ 2) hε2 hε2'
    rw [if_neg hne]
    apply ENNReal.ofReal_le_ofReal
    set N : ℝ := ((hammingCoverNum (ε ^ 2) Pol).toNat : ℝ)
    have hN0 : 0 ≤ N := by positivity
    have ht : Dc * (1 / ε ^ 2) ^ ω = Dc * ε ^ (-(2 * ω)) := by
      congr 1
      rw [one_div, Real.inv_rpow (by positivity), Real.rpow_neg hε0.le, Real.rpow_mul hε0.le]
      norm_num
    have htnn : 0 ≤ Dc * ε ^ (-(2 * ω)) := by positivity
    have hlog : Real.log N ≤ |Real.log Cc| + Dc * ε ^ (-(2 * ω)) := by
      rcases hN0.eq_or_lt with h | h
      · rw [← h, Real.log_zero]; positivity
      · calc Real.log N ≤ Real.log (Cc * Real.exp (Dc * (1 / ε ^ 2) ^ ω)) :=
              Real.log_le_log h hle
          _ = Real.log Cc + Dc * (1 / ε ^ 2) ^ ω := by
              rw [Real.log_mul hCc.ne' (Real.exp_pos _).ne', Real.log_exp]
          _ ≤ |Real.log Cc| + Dc * ε ^ (-(2 * ω)) := by rw [ht]; linarith [le_abs_self (Real.log Cc)]
    have hsq : ∀ u : ℝ, 0 ≤ u → Real.sqrt u ≤ 1 + u := by
      intro u hu
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    calc Real.sqrt (Real.log N) ≤ 1 + max (Real.log N) 0 := by
          rcases le_total (Real.log N) 0 with h | h
          · rw [Real.sqrt_eq_zero'.2 h]; positivity
          · rw [max_eq_left h]; exact hsq _ h
      _ ≤ g ε := by
          simp only [hg, hA]
          have := abs_nonneg (Real.log Cc)
          rcases le_total (Real.log N) 0 with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
  unfold entropyIntegral
  rw [← lt_top_iff_ne_top]
  rw [setLIntegral_congr (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)).symm]
  calc _ ≤ ∫⁻ ε in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g ε) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).2
          (Filter.Eventually.of_forall hbound))
    _ < ⊤ := hgint.lintegral_lt_top


theorem opl_law_prob {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d) :
    IsProbabilityMeasure M.law := by
  unfold Model.law; infer_instance

/-- The outcome vector is a.s. bounded by `|B|` under the joint law. -/
theorem opl_law_bound {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) :
    ∀ᵐ ω ∂M.law, ∀ a, |ω.2.1 a| ≤ |B| := by
  have hmeasS : MeasurableSet {ω : Draw X d | ∀ a, |ω.2.1 a| ≤ |B|} := by
    have : {ω : Draw X d | ∀ a, |ω.2.1 a| ≤ |B|} = ⋂ a, {ω : Draw X d | |ω.2.1 a| ≤ |B|} := by
      ext ω; simp
    rw [this]
    refine MeasurableSet.iInter fun a => measurableSet_le ?_ measurable_const
    exact ((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd)).abs
  unfold Model.law
  refine Measure.ae_compProd_of_ae_ae hmeasS (Filter.Eventually.of_forall fun x => ?_)
  rw [Kernel.prod_apply]
  exact (Measure.quasiMeasurePreserving_fst).ae
    ((hB x).mono fun y hy a => (hy a).trans (le_abs_self B))

theorem opl_mu_bound {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) (x : X) (a : Fin d) :
    |M.μ x a| ≤ |B| := by
  have := norm_integral_le_of_norm_le_const (μ := M.κY x) (C := |B|)
    (f := fun y : Fin d → ℝ => y a) ((hB x).mono fun y hy => by
      simpa using (hy a).trans (le_abs_self B))
  simpa [Model.μ, probReal_univ] using this

theorem opl_Gamma_measurable {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d)
    (π : X → Fin d) (hπ : Measurable π) :
    Measurable fun ω : Draw X d => M.Γ (obs ω) (π ω.1) := by
  have hμm : ∀ j, Measurable fun x => M.μ x j := fun j =>
    (StronglyMeasurable.integral_kernel (κ := M.κY) (f := fun y : Fin d → ℝ => y j)
      (measurable_pi_apply j).stronglyMeasurable).measurable
  have hem : ∀ j, Measurable fun x => M.e x j := fun j =>
    (M.κA.measurable_coe (measurableSet_singleton j)).ennreal_toReal
  let H : Draw X d × (Fin d × Fin d) → ℝ := fun p =>
    M.μ p.1.1 p.2.2 + if p.2.1 = p.2.2 then (p.1.2.1 p.2.1 - M.μ p.1.1 p.2.1) / M.e p.1.1 p.2.1
      else 0
  have hH : Measurable H := by
    refine measurable_from_prod_countable_left fun y => ?_
    dsimp only [H]
    by_cases h : y.1 = y.2
    · simp only [h, if_true]
      exact ((hμm _).comp measurable_fst).add
        ((((measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)).sub
          ((hμm _).comp measurable_fst)).div ((hem _).comp measurable_fst))
    · simp only [h, if_false, add_zero]
      exact (hμm _).comp measurable_fst
  have : (fun ω : Draw X d => M.Γ (obs ω) (π ω.1)) =
      H ∘ fun ω => (ω, (ω.2.2, π ω.1)) := rfl
  rw [this]
  exact hH.comp (measurable_id.prodMk
    ((measurable_snd.comp measurable_snd).prodMk (hπ.comp measurable_fst)))

theorem opl_Gamma_bound {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d)
    (η : ℝ) (hη : 0 < η) (hover : ∀ x a, η ≤ M.e x a)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) :
    ∀ᵐ ω ∂M.law, ∀ j, |M.Γ (obs ω) j| ≤ |B| + 2 * |B| / η := by
  filter_upwards [opl_law_bound M B hB] with ω hω j
  change |M.μ ω.1 j + (if ω.2.2 = j then (ω.2.1 ω.2.2 - M.μ ω.1 ω.2.2) / M.e ω.1 ω.2.2 else 0)|
    ≤ |B| + 2 * |B| / η
  have h1 := opl_mu_bound M B hB ω.1 j
  by_cases h : ω.2.2 = j
  · rw [if_pos h]
    have h2 := opl_mu_bound M B hB ω.1 ω.2.2
    have h3 := hω ω.2.2
    have he := hover ω.1 ω.2.2
    have hepos : 0 < M.e ω.1 ω.2.2 := lt_of_lt_of_le hη he
    have hq : |(ω.2.1 ω.2.2 - M.μ ω.1 ω.2.2) / M.e ω.1 ω.2.2| ≤ 2 * |B| / η := by
      rw [abs_div, abs_of_pos hepos]
      have hnum : |ω.2.1 ω.2.2 - M.μ ω.1 ω.2.2| ≤ 2 * |B| := by
        calc _ ≤ |ω.2.1 ω.2.2| + |M.μ ω.1 ω.2.2| := abs_sub _ _
          _ ≤ 2 * |B| := by linarith
      calc _ ≤ 2 * |B| / M.e ω.1 ω.2.2 := by gcongr
        _ ≤ 2 * |B| / η := by gcongr
    calc _ ≤ |M.μ ω.1 j| + |(ω.2.1 ω.2.2 - M.μ ω.1 ω.2.2) / M.e ω.1 ω.2.2| := abs_add_le _ _
      _ ≤ _ := by linarith
  · rw [if_neg h, add_zero]
    have : 0 ≤ 2 * |B| / η := by positivity
    linarith
end


-- ===== from Oracle2.lean =====
section
open MeasureTheory ProbabilityTheory Filter Topology
open OfflinePolicyLearning.Regret

namespace OPLOracle

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

lemma integral_coord {W : Type*} [MeasurableSpace W] {ι : Type*} [Fintype ι]
    {ν : Measure W} [IsProbabilityMeasure ν] (g : W → ℝ)
    (hg : Integrable g ν) (i : ι) :
    ∫ Z, g (Z i) ∂(Measure.pi fun _ : ι => ν) = ∫ w, g w ∂ν := by
  have hmp := measurePreserving_eval (fun _ : ι => ν) i
  have hg' : Integrable g (Measure.map (Function.eval i) (Measure.pi fun _ : ι => ν)) := by
    rw [hmp.map_eq]; exact hg
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map (measurable_pi_apply i).aemeasurable hg'.aestronglyMeasurable]

lemma ofReal_rpow_half (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal x ^ (1 / 2 : ℝ) = ENNReal.ofReal (Real.sqrt x) := by
  rw [ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]

/-- The oracle score along a policy is integrable and has mean `Q(π)`. -/
lemma integral_Gamma_eq_Q (M : Model X d) (η : ℝ) (hη : 0 < η) (hover : ∀ x a, η ≤ M.e x a)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B) (π : X → Fin d) (hπ : Measurable π) :
    Integrable (fun ω : Draw X d => M.Γ (obs ω) (π ω.1)) M.law ∧
      ∫ ω, M.Γ (obs ω) (π ω.1) ∂M.law = M.Q π := by
  have := opl_law_prob M
  have hm := opl_Gamma_measurable M π hπ
  have hint : Integrable (fun ω : Draw X d => M.Γ (obs ω) (π ω.1)) M.law := by
    refine (integrable_const (|B| + 2 * |B| / η)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [opl_Gamma_bound M η hη hover B hB] with ω hω
    rw [Real.norm_eq_abs]; exact hω _
  refine ⟨hint, ?_⟩
  have h48 := eq48_oracle_value_unbiased M η hη hover B hB π hπ 1 le_rfl
  rw [← h48]
  have hc := integral_coord (ι := Fin 1) (ν := M.law) _ hint 0
  rw [← hc]
  unfold Model.sample Model.Qtilde
  congr 1
  ext D
  simp

theorem oracle_concentration (M : Model X d)
    (η : ℝ) (hη : 0 < η) (hover : ∀ x a, η ≤ M.e x a)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B)
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (Cc Dc ω : ℝ) (hCc : 0 < Cc) (hDc : 0 < Dc) (hω : 0 < ω) (hω' : ω < 1 / 2)
    (h3 : ∀ ε : ℝ, 0 < ε → ε < 1 → hammingCoverNum ε Pol ≠ ⊤ ∧
      ((hammingCoverNum ε Pol).toNat : ℝ) ≤ Cc * Real.exp (Dc * (1 / ε) ^ ω)) :
    ∀ ε : ℝ, 0 < ε → ∃ Mc : ℝ, 0 < Mc ∧ ∃ N : ℕ, ∀ n ≥ N,
      M.sample n {D | ∃ πa ∈ Pol, ∃ πb ∈ Pol,
        Mc / Real.sqrt n < |M.Δtilde D πa πb - M.Δ πa πb|} ≤ ENNReal.ofReal ε := by
  intro ε hε
  have := opl_law_prob M
  have hκ := opl_entropyIntegral_ne_top Pol Cc Dc ω hCc hDc hω hω' h3
  set G : ℝ := |B| + 2 * |B| / η with hG
  have hG0 : 0 ≤ G := by positivity
  obtain ⟨C, hC0, hC⟩ := uniform_pair_tail_bound (W := Draw X d) Pol hPol hPmeas hperm hκ
  set K : ℝ := C * (2 * d * G) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K / ε + 1, by positivity, 1, ?_⟩
  intro n hn
  set Mc := K / ε + 1 with hMc
  have hMcpos : 0 < Mc := by positivity
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  -- the function class
  let φ : Draw X d → Fin d × Fin d → ℝ := fun w l => M.Γ (obs w) l.1 - M.Γ (obs w) l.2
  let β : Draw X d → ℝ := fun w => 2 * ∑ l : Fin d, |M.Γ (obs w) l|
  have hΓm : ∀ l : Fin d, Measurable fun w : Draw X d => M.Γ (obs w) l := fun l =>
    opl_Gamma_measurable M (fun _ => l) measurable_const
  have hφm : ∀ l, Measurable fun w => φ w l := fun l => (hΓm l.1).sub (hΓm l.2)
  have hφ0 : ∀ w l, φ w (l, l) = 0 := fun w l => by simp [φ]
  have hβm : Measurable β :=
    measurable_const.mul (Finset.measurable_sum _ fun l _ => (hΓm l).abs)
  have hβ : ∀ w l, |φ w l| ≤ β w := by
    intro w l
    simp only [φ, β]
    by_cases hl : l.1 = l.2
    · rw [hl, sub_self, abs_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    · have h1 : |M.Γ (obs w) l.1| + |M.Γ (obs w) l.2| ≤ ∑ l' : Fin d, |M.Γ (obs w) l'| := by
        rw [← Finset.sum_pair (f := fun l' => |M.Γ (obs w) l'|) hl]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)
      have h2 := abs_sub (M.Γ (obs w) l.1) (M.Γ (obs w) l.2)
      have h3 : 0 ≤ ∑ l' : Fin d, |M.Γ (obs w) l'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
  have hβbd : ∀ᵐ w ∂M.law, β w ≤ 2 * d * G := by
    filter_upwards [opl_Gamma_bound M η hη hover B hB] with w hw
    simp only [β]
    have : ∑ l : Fin d, |M.Γ (obs w) l| ≤ ∑ _l : Fin d, G := Finset.sum_le_sum fun l _ => hw l
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    linarith
  have hβnn : ∀ w, 0 ≤ β w := fun w =>
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hβint : Integrable β M.law := by
    refine (integrable_const (2 * d * G)).mono' hβm.aestronglyMeasurable ?_
    filter_upwards [hβbd] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hβnn w)]; exact hw
  -- integral of the class functions
  have hpfint : ∀ πa ∈ Pol, ∀ πb ∈ Pol,
      ∫ w, φ w (πa w.1, πb w.1) ∂M.law = M.Q πa - M.Q πb := by
    intro πa ha πb hb
    obtain ⟨ia, ea⟩ := integral_Gamma_eq_Q M η hη hover B hB πa (hPmeas _ ha)
    obtain ⟨ib, eb⟩ := integral_Gamma_eq_Q M η hη hover B hB πb (hPmeas _ hb)
    simp only [φ]
    rw [integral_sub ia ib, ea, eb]
  -- the event is contained in the tail event
  set c : ENNReal := ENNReal.ofReal (Mc * Real.sqrt n) with hc
  have hc0 : c ≠ 0 := by rw [hc]; simp; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hsub : {D : Fin n → Draw X d | ∃ πa ∈ Pol, ∃ πb ∈ Pol,
      Mc / Real.sqrt n < |M.Δtilde D πa πb - M.Δ πa πb|} ⊆
      {D | c ≤ ⨆ πa ∈ Pol, ⨆ πb ∈ Pol, ENNReal.ofReal
        |∑ i, (φ (D i) (πa (D i).1, πb (D i).1) - ∫ w, φ w (πa w.1, πb w.1) ∂M.law)|} := by
    rintro D ⟨πa, ha, πb, hb, hlt⟩
    simp only [Set.mem_setOf_eq]
    refine le_iSup₂_of_le πa ha (le_iSup₂_of_le πb hb ?_)
    apply ENNReal.ofReal_le_ofReal
    have heq : M.Δtilde D πa πb - M.Δ πa πb =
        (1 / n : ℝ) * ∑ i, (φ (D i) (πa (D i).1, πb (D i).1) -
          ∫ w, φ w (πa w.1, πb w.1) ∂M.law) := by
      rw [hpfint πa ha πb hb]
      simp only [Model.Δtilde, Model.Δ, Model.Qtilde, φ, obs]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    rw [heq, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / n)] at hlt
    set S := |∑ i, (φ (D i) (πa (D i).1, πb (D i).1) - ∫ w, φ w (πa w.1, πb w.1) ∂M.law)|
      with hS
    have h1 : Mc / Real.sqrt n * n < S := by
      have := mul_lt_mul_of_pos_right hlt hnpos
      have e : 1 / (n : ℝ) * S * n = S := by field_simp
      linarith
    have h2 : Mc * Real.sqrt n = Mc / Real.sqrt n * n := by
      have := Real.mul_self_sqrt hnpos.le
      field_simp
      linarith
    rw [h2]; exact h1.le
  have htail := hC M.law Prod.fst measurable_fst φ hφm hφ0 β hβm hβint hβ (Fin n) c hc0 hct
  have hβ2 : ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂M.law ≤ ENNReal.ofReal ((2 * d * G) ^ 2) := by
    calc ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂M.law ≤ ∫⁻ _w, ENNReal.ofReal ((2 * d * G) ^ 2) ∂M.law := by
          apply lintegral_mono_ae
          filter_upwards [hβbd] with w hw
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hβnn w) hw 2)
      _ = _ := by simp
  have hsq : ((Fintype.card (Fin n) : ENNReal) * ∫⁻ w, ENNReal.ofReal (β w ^ 2) ∂M.law) ^
      (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt n * (2 * d * G)) := by
    calc _ ≤ (ENNReal.ofReal (n * (2 * d * G) ^ 2)) ^ (1 / 2 : ℝ) := by
          apply ENNReal.rpow_le_rpow _ (by norm_num)
          rw [ENNReal.ofReal_mul hnpos.le, Fintype.card_fin, ENNReal.ofReal_natCast]
          gcongr
      _ = _ := by
          rw [ofReal_rpow_half _ (by positivity), Real.sqrt_mul hnpos.le,
            Real.sqrt_sq (by positivity)]
  calc M.sample n _ ≤ M.sample n _ := measure_mono hsub
    _ ≤ _ := htail
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.sqrt n * (2 * d * G)) / c := by
        gcongr
    _ = ENNReal.ofReal (K / Mc) := by
        rw [← ENNReal.ofReal_mul (by positivity), hc,
          ← ENNReal.ofReal_div_of_pos (by positivity)]
        congr 1
        rw [hK]
        field_simp
    _ ≤ ENNReal.ofReal ε := by
        apply ENNReal.ofReal_le_ofReal
        rw [div_le_iff₀ hMcpos, hMc]
        have : K = ε * (K / ε) := by field_simp
        nlinarith

end OPLOracle
end


open MeasureTheory ProbabilityTheory Filter Topology
open OfflinePolicyLearning.Regret

theorem solution {X : Type*} [MeasurableSpace X] {d : ℕ} (M : Model X d)
    (η : ℝ) (hη : 0 < η) (hover : ∀ x a, η ≤ M.e x a)
    (B : ℝ) (hB : ∀ x, ∀ᵐ y ∂(M.κY x), ∀ a, |y a| ≤ B)
    (Pol : Set (X → Fin d)) (hPol : Pol.Nonempty) (hPmeas : ∀ π ∈ Pol, Measurable π)
    (hperm : ∀ (m : ℕ) (s : Fin m → Fin d),
      MeasurableSet {x : Fin m → X | ∃ π ∈ Pol, ∀ i, π (x i) = s i})
    (Cc Dc ω : ℝ) (hCc : 0 < Cc) (hDc : 0 < Dc) (hω : 0 < ω) (hω' : ω < 1 / 2)
    (h3 : ∀ ε : ℝ, 0 < ε → ε < 1 → hammingCoverNum ε Pol ≠ ⊤ ∧
      ((hammingCoverNum ε Pol).toNat : ℝ) ≤ Cc * Real.exp (Dc * (1 / ε) ^ ω)) :
    ∀ ε : ℝ, 0 < ε → ∃ Mc : ℝ, 0 < Mc ∧ ∃ N : ℕ, ∀ n ≥ N,
      M.sample n {D | ∃ πa ∈ Pol, ∃ πb ∈ Pol,
        Mc / Real.sqrt n < |M.Δtilde D πa πb - M.Δ πa πb|} ≤ ENNReal.ofReal ε :=
  OPLOracle.oracle_concentration M η hη hover B hB Pol hPol hPmeas hperm Cc Dc ω hCc hDc hω hω' h3

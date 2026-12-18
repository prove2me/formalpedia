-- Prove2me | solution 1 for RobustTrust.mva_le_inv_card
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:22:55.440358+00:00
-- url     : https://prove2.me/submissions/1706cbaf-d8ab-4292-a3be-121e8b466eb9

import Mathlib
import Definitions.hex_89.hex_8d.Def_RobustTrust_Alignment
open MeasureTheory ProbabilityTheory Set

namespace MvaCard
open RobustTrust

variable {Ω : Type} [Fintype Ω]

lemma cont_coord (ω : Ω) : Continuous (fun a : Belief Ω => a.1 ω) :=
  (continuous_apply ω).comp continuous_subtype_val

lemma meas_coord (ω : Ω) : Measurable (fun a : Belief Ω => a.1 ω) := (cont_coord ω).measurable

lemma coord_mem (a : Belief Ω) (ω : Ω) : a.1 ω ∈ Icc (0:ℝ) 1 :=
  ⟨a.2.1 ω, by
    have h := a.2.2
    rw [← h]
    exact Finset.single_le_sum (fun i _ => a.2.1 i) (Finset.mem_univ ω)⟩

lemma integrable_coord (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) (c : ℝ) :
    Integrable (fun s : Belief Ω => s.1 ω - c) τ := by
  refine Integrable.sub ?_ (integrable_const c)
  refine Integrable.of_bound (meas_coord ω).aestronglyMeasurable 1 ?_
  exact Filter.Eventually.of_forall (fun s => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(coord_mem s ω).1, (coord_mem s ω).2])

lemma integrable_coord0 (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (ω : Ω) :
    Integrable (fun s : Belief Ω => s.1 ω) τ :=
  (integrable_coord τ ω 0).congr (Filter.Eventually.of_forall (fun s => by simp))

/-- Real value of the message law. -/
lemma msgLaw_real (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ) (hα : α ∈ Icc (0:ℝ) 1)
    (β : ReportStrat Ω) (A : Set (Belief Ω)) (hA : MeasurableSet A) :
    (msgLaw τ α β A).toReal = α * (τ A).toReal + (1 - α) * ∫ s, (β.1 s A).toReal ∂τ := by
  haveI := β.2
  unfold msgLaw
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply hA β.1.aemeasurable, smul_eq_mul, smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_)]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1,
      ENNReal.toReal_ofReal (by linarith [hα.2])]
    congr 2
    rw [integral_toReal]
    · exact (β.1.measurable_coe hA).aemeasurable
    · exact Filter.Eventually.of_forall (fun s => measure_lt_top _ _)
  · refine ne_top_of_le_ne_top (ENNReal.one_ne_top) ?_
    calc ∫⁻ s, β.1 s A ∂τ ≤ ∫⁻ _s, 1 ∂τ := lintegral_mono (fun s => prob_le_one)
      _ = 1 := by simp

/-- Uninformativeness in terms of the centred coordinates. -/
lemma uninf_iff (μ₀ : Belief Ω) (τ : Measure (Belief Ω)) [IsProbabilityMeasure τ] (α : ℝ)
    (hα : α ∈ Icc (0:ℝ) 1) (β : ReportStrat Ω) :
    IsUninformative τ α β μ₀ ↔ ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ = 0 := by
  haveI := β.2
  have key : ∀ (ω : Ω) (A : Set (Belief Ω)), MeasurableSet A →
      (∫ m in A, (μ₀.1 ω) ∂(msgLaw τ α β) -
        (α * ∫ s in A, s.1 ω ∂τ + (1 - α) * ∫ s, s.1 ω * (β.1 s A).toReal ∂τ)) =
      -(α * ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ +
        (1 - α) * ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ) := by
    intro ω A hA
    rw [setIntegral_const, smul_eq_mul, measureReal_def, msgLaw_real τ α hα β A hA]
    have hb : ∀ s, (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := fun s =>
      ⟨ENNReal.toReal_nonneg, by
        have := prob_le_one (μ := β.1 s) (s := A)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
    have i1 : Integrable (fun s : Belief Ω => s.1 ω * (β.1 s A).toReal) τ := by
      refine Integrable.of_bound ((meas_coord ω).mul
        (β.1.measurable_coe hA).ennreal_toReal).aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coord_mem s ω).1,
          abs_of_nonneg (hb s).1]
        nlinarith [(coord_mem s ω).1, (coord_mem s ω).2, (hb s).1, (hb s).2])
    have i2 : Integrable (fun s : Belief Ω => (β.1 s A).toReal) τ := by
      refine Integrable.of_bound (β.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1 ?_
      exact Filter.Eventually.of_forall (fun s => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hb s).1]; exact (hb s).2)
    have e1 : ∫ s in A, (s.1 ω - μ₀.1 ω) ∂τ = ∫ s in A, s.1 ω ∂τ - (τ A).toReal * μ₀.1 ω := by
      rw [integral_sub, setIntegral_const, smul_eq_mul, measureReal_def]
      · exact (integrable_coord0 τ ω).integrableOn
      · exact integrable_const _
    have e2 : ∫ s, (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal ∂τ =
        ∫ s, s.1 ω * (β.1 s A).toReal ∂τ - μ₀.1 ω * ∫ s, (β.1 s A).toReal ∂τ := by
      rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
      congr 1; funext s; ring
    rw [e1, e2]; ring
  constructor
  · intro h ω A hA
    have := key ω A hA
    rw [h.2 ω A hA, sub_self] at this
    linarith
  · intro h
    refine ⟨measurable_const, fun ω A hA => ?_⟩
    have := key ω A hA
    rw [h ω A hA, neg_zero] at this
    linarith

lemma fin_integral (τ : Measure (Belief Ω)) [IsFiniteMeasure τ] (F : Finset (Belief Ω))
    (hF : ∀ᵐ s ∂τ, s ∈ (F : Set (Belief Ω))) (f : Belief Ω → ℝ) (hf : Integrable f τ) :
    ∫ s, f s ∂τ = ∑ s ∈ F, τ.real {s} * f s := by
  have h := Measure.restrict_eq_self_of_ae_mem hF
  calc ∫ s, f s ∂τ = ∫ s in (F : Set (Belief Ω)), f s ∂τ := by rw [h]
    _ = ∑ s ∈ F, τ.real {s} * f s := by
      rw [setIntegral_finset F hf.integrableOn]; simp [smul_eq_mul]

lemma realb_mem (β : ReportStrat Ω) (s : Belief Ω) (A : Set (Belief Ω)) :
    (β.1 s A).toReal ∈ Icc (0:ℝ) 1 := by
  haveI := β.2
  exact ⟨ENNReal.toReal_nonneg, by
    have := prob_le_one (μ := β.1 s) (s := A)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩

theorem main (μ₀ : Belief Ω) (τ : Measure (Belief Ω))
    (hτ : IsAdviserInfo μ₀ τ) (hfin : (adviserSupport τ).Finite)
    (hR : adviceRank τ = (adviserSupport τ).ncard) :
    mva τ μ₀ ≤ 1 / (adviceRank τ : ℝ) := by
  classical
  obtain ⟨hprob, hpos, hbar⟩ := hτ
  set M := adviserSupport τ with hM
  set F := hfin.toFinset with hFdef
  have hFM : (F : Set (Belief Ω)) = M := hfin.coe_toFinset
  have hae : ∀ᵐ s ∂τ, s ∈ (F : Set (Belief Ω)) := by
    rw [hFM]; exact Measure.support_mem_ae
  -- positivity of atoms
  have hatom : ∀ s ∈ F, 0 < τ.real {s} := by
    intro s hs
    have hsM : s ∈ M := by rw [← hFM]; exact hs
    have hU : ((F.erase s : Finset (Belief Ω)) : Set (Belief Ω))ᶜ ∈ nhds s := by
      apply (Finset.finite_toSet _).isClosed.isOpen_compl.mem_nhds
      simp
    have h1 := (Measure.mem_support_iff_forall s).1 hsM _ hU
    have h2 : τ ((F.erase s : Finset (Belief Ω)) : Set (Belief Ω))ᶜ ≤ τ {s} := by
      calc τ ((F.erase s : Finset (Belief Ω)) : Set (Belief Ω))ᶜ
          ≤ τ ({s} ∪ (F : Set (Belief Ω))ᶜ) := by
            apply measure_mono
            intro x hx
            by_cases hxs : x = s
            · left; exact hxs
            · right; intro hxF; apply hx; simp [hxs, hxF]
        _ ≤ τ {s} + τ (F : Set (Belief Ω))ᶜ := measure_union_le _ _
        _ = τ {s} := by
          have h0 : τ (F : Set (Belief Ω))ᶜ = 0 := mem_ae_iff.1 hae
          rw [h0]; simp
    rw [measureReal_def]
    exact ENNReal.toReal_pos (lt_of_lt_of_le h1 h2).ne' (measure_ne_top _ _)
  -- linear independence
  have hcardF : adviceRank τ = F.card := by
    rw [hR, ← hFM, Set.ncard_coe_finset]
  have hli : LinearIndependent ℝ (fun x : (F : Set (Belief Ω)) => (x.1).1) := by
    rw [linearIndependent_iff_card_eq_finrank_span]
    have : Set.range (fun x : (F : Set (Belief Ω)) => (x.1).1) = Subtype.val '' M := by
      rw [← hFM]; ext y; simp
    rw [this]
    have h2 : Fintype.card (F : Set (Belief Ω)) = F.card := by simp
    rw [h2, ← hcardF]
    rfl
  -- the bound for each feasible α
  have hFne : F.Nonempty := ⟨_, (Finset.card_pos.1 (lt_of_lt_of_le zero_lt_one
    (by
      by_contra hc
      push Not at hc
      have : F = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [this] at hae
      simp at hae
      exact (IsProbabilityMeasure.ne_zero τ) hae))).choose_spec⟩
  have hcpos : (0:ℝ) < F.card := by exact_mod_cast Finset.card_pos.2 hFne
  rw [hcardF]
  apply Real.sSup_le _ (by positivity)
  rintro α ⟨hα, β, hβ⟩
  haveI := β.2
  have hE := (uninf_iff μ₀ τ α hα β).1 hβ
  -- G s A
  set G : Belief Ω → Set (Belief Ω) → ℝ :=
    fun s A => α * (A.indicator (fun _ => (1:ℝ)) s) + (1 - α) * (β.1 s A).toReal with hG
  have hGconst : ∀ A, MeasurableSet A → ∀ s ∈ F, ∀ t ∈ F, G s A = G t A := by
    intro A hA
    set Q := ∑ t ∈ F, τ.real {t} * G t A with hQ
    -- vector identity
    have hvec : ∀ ω, ∑ s ∈ F, (τ.real {s} * (G s A - Q)) * s.1 ω = 0 := by
      intro ω
      have h1 := hE ω A hA
      have hi1 : Integrable (fun s : Belief Ω => A.indicator (fun s => s.1 ω - μ₀.1 ω) s) τ :=
        (integrable_coord τ ω _).indicator hA
      have hi2 : Integrable (fun s : Belief Ω => (s.1 ω - μ₀.1 ω) * (β.1 s A).toReal) τ := by
        refine (integrable_coord τ ω _).mul_of_top_left ?_
        refine memLp_top_of_bound (β.1.measurable_coe hA).ennreal_toReal.aestronglyMeasurable 1
          (Filter.Eventually.of_forall (fun s => ?_))
        rw [Real.norm_eq_abs, abs_of_nonneg (realb_mem β s A).1]; exact (realb_mem β s A).2
      rw [← integral_indicator hA, fin_integral τ F hae _ hi1, fin_integral τ F hae _ hi2] at h1
      have hb := hbar ω
      rw [fin_integral τ F hae _ (integrable_coord0 τ ω)] at hb
      have : ∑ s ∈ F, (τ.real {s} * (G s A - Q)) * s.1 ω =
          α * ∑ s ∈ F, τ.real {s} * A.indicator (fun s => s.1 ω - μ₀.1 ω) s +
            (1 - α) * ∑ s ∈ F, τ.real {s} * ((s.1 ω - μ₀.1 ω) * (β.1 s A).toReal) := by
        have e1 : ∑ s ∈ F, (τ.real {s} * (G s A - Q)) * s.1 ω =
            ∑ s ∈ F, τ.real {s} * G s A * (s.1 ω - μ₀.1 ω) := by
          have : ∑ s ∈ F, τ.real {s} * G s A * (s.1 ω - μ₀.1 ω) =
              ∑ s ∈ F, τ.real {s} * G s A * s.1 ω - Q * μ₀.1 ω := by
            rw [hQ, Finset.sum_mul, ← Finset.sum_sub_distrib]
            congr 1; funext s; ring
          rw [this, ← hb, Finset.mul_sum, ← Finset.sum_sub_distrib]
          congr 1; funext s; ring
        rw [e1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; funext s
        simp only [hG, indicator]
        split_ifs <;> ring
      rw [this, h1]
    have := (Fintype.linearIndependent_iff.1 hli)
      (fun x => τ.real {x.1} * (G x.1 A - Q)) (by
        funext ω
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [← hvec ω]
        exact (Finset.sum_coe_sort F (fun s => (τ.real {s} * (G s A - Q)) * s.1 ω)))
    intro s hs t ht
    have hs' := this ⟨s, hs⟩
    have ht' := this ⟨t, ht⟩
    simp only at hs' ht'
    have e1 : G s A = Q := by
      have := mul_eq_zero.1 hs'
      rcases this with h | h
      · exact absurd h (hatom s hs).ne'
      · linarith
    have e2 : G t A = Q := by
      have := mul_eq_zero.1 ht'
      rcases this with h | h
      · exact absurd h (hatom t ht).ne'
      · linarith
    rw [e1, e2]
  obtain ⟨s₀, hs₀⟩ := hFne
  have hGt : ∀ t ∈ F, α ≤ G s₀ {t} := by
    intro t ht
    rw [hGconst {t} (measurableSet_singleton t) s₀ hs₀ t ht]
    simp only [hG, indicator_of_mem (mem_singleton t)]
    have := (realb_mem β t {t}).1
    nlinarith [hα.2]
  have hsum : ∑ t ∈ F, G s₀ {t} ≤ 1 := by
    simp only [hG, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ t ∈ F, ({t} : Set (Belief Ω)).indicator (fun _ => (1:ℝ)) s₀ = 1 := by
      rw [Finset.sum_eq_single s₀]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro h; exact absurd hs₀ h
    have h2 : ∑ t ∈ F, (β.1 s₀ {t}).toReal ≤ 1 := by
      have : ∑ t ∈ F, (β.1 s₀ {t}).toReal = (β.1 s₀).real (F : Set (Belief Ω)) := by
        rw [← sum_measureReal_singleton]; rfl
      rw [this]; exact measureReal_le_one
    rw [h1]; nlinarith [hα.1, hα.2]
  have : (F.card : ℝ) * α ≤ 1 := by
    calc (F.card : ℝ) * α = ∑ _t ∈ F, α := by simp
      _ ≤ ∑ t ∈ F, G s₀ {t} := Finset.sum_le_sum hGt
      _ ≤ 1 := hsum
  rw [le_div_iff₀ hcpos]; linarith

end MvaCard

theorem solution {Ω : Type} [Fintype Ω] (μ₀ : RobustTrust.Belief Ω) (τ : Measure (RobustTrust.Belief Ω))
    (hτ : RobustTrust.IsAdviserInfo μ₀ τ) (hfin : (RobustTrust.adviserSupport τ).Finite)
    (hR : RobustTrust.adviceRank τ = (RobustTrust.adviserSupport τ).ncard) :
    RobustTrust.mva τ μ₀ ≤ 1 / (RobustTrust.adviceRank τ : ℝ) :=
  MvaCard.main μ₀ τ hτ hfin hR

-- Prove2me | solution 1 for OnlineRealSampling.Exact.Aux.sample_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:31:56.305129+00:00
-- url     : https://prove2.me/submissions/af34d487-e81b-4398-a3ad-5e8c33ad2810

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_df.hex_a5.Thm_OnlineRealSampling_Exact_Aux_sample_local
import Theorems.hex_3e.hex_5e.Thm_OnlineRealSampling_Exact_Aux_coin_stopping_indep
import Theorems.hex_89.hex_e5.Thm_OnlineRealSampling_Exact_Aux_sample_law
import Theorems.hex_97.hex_18.Thm_OnlineRealSampling_Exact_proposition_5_4
open MeasureTheory
open scoped ENNReal
open OnlineRealSampling.Exact

namespace F10

instance fairBit_isProb : IsProbabilityMeasure fairBit := by
  constructor
  simp only [fairBit, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel] <;> norm_num

instance coin_isProb : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- The stopping time of a `Sample` run. -/
noncomputable def tauS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (ω : ℕ → Bool) : Option ℕ :=
  (sampleRun w O z M Δ ω).map (·.T)

/-- Section of a `Sample` event. -/
def secS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (P : SampleOut → Prop) : Set (ℕ → Bool) :=
  {ω | ∃ out, sampleRun w O z M Δ ω = some out ∧ P out}

lemma stopS (w : ℕ) (O : OracleAccess) (z M Δ : ℕ) (P : SampleOut → Prop)
    (A : Set (ℕ → Bool)) (hA : MeasurableSet A) :
    MeasurableSet (secS w O z M Δ P) ∧
      coinMeasure {ω | ω ∈ secS w O z M Δ P ∧ ∃ n, tauS w O z M Δ ω = some n ∧
        (fun j => ω (n + j)) ∈ A} = coinMeasure (secS w O z M Δ P) * coinMeasure A := by
  apply Aux.coin_stopping_indep
  · intro ω n h ω' hω'
    unfold tauS at h ⊢
    obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [Aux.sample_local w O z M Δ ω ω' out hout hω']
    rfl
  · rintro ω ⟨out, hout, hP⟩
    refine ⟨out.T, by simp [tauS, hout], fun ω' hω' => ⟨out, ?_, hP⟩⟩
    exact Aux.sample_local w O z M Δ ω ω' out hout hω'
  · exact hA

lemma measS (w : ℕ) (O : OracleAccess) (M Δ : ℕ) (P : SampleOut → Prop) :
    MeasurableSet {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} := by
  have : {p : ℕ × (ℕ → Bool) | ∃ out, sampleOn w O M Δ p = some out ∧ P out} =
      ⋃ z : ℕ, ({z} : Set ℕ) ×ˢ secS w O z M Δ P := by
    ext ⟨a, ω⟩; simp [secS, sampleOn]
  rw [this]
  exact MeasurableSet.iUnion fun z =>
    (measurableSet_singleton z).prod (stopS w O z M Δ P Set.univ MeasurableSet.univ).1

lemma step_apply (M : ℕ) (S : Set (ℕ × (ℕ → Bool))) (hS : MeasurableSet S) :
    stepMeasure M S = ∑ z ∈ Finset.range M, (M : ℝ≥0∞)⁻¹ * coinMeasure (Prod.mk z ⁻¹' S) := by
  unfold stepMeasure
  rw [Measure.prod_apply hS]
  unfold uniformNat
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp only [lintegral_dirac, smul_eq_mul]
  rw [Finset.mul_sum]

end F10

namespace F10

lemma lint_step (m : ℕ) (g : ℕ → (ℕ → Bool) → ℝ≥0∞) (hg : ∀ z, Measurable (g z)) :
    ∫⁻ p, g p.1 p.2 ∂(stepMeasure m) =
      ∑ z ∈ Finset.range m, (m : ℝ≥0∞)⁻¹ * ∫⁻ ω, g z ω ∂coinMeasure := by
  unfold stepMeasure
  rw [lintegral_prod]
  · unfold uniformNat
    rw [lintegral_smul_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac, smul_eq_mul]
    rw [Finset.mul_sum]
  · exact (measurable_from_prod_countable_right (fun z => hg z)).aemeasurable

end F10

open OnlineRealSampling.Exact

theorem solution (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) :
    ∃ q : ℕ → ℕ → ℝ≥0∞,
      (∀ x m', q x m' ≠ 0 → 1 ≤ m' ∧ m' ≤ Δ) ∧
      (∀ x, ∑' m', q x m' = ENNReal.ofReal (pmf O.F x)) ∧
      ∀ G : ℕ → ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞, (∀ x m' z', Measurable (G x m' z')) →
        ∫⁻ p, (match sampleOn w O.toOracleAccess M Δ p with
            | none => 0
            | some out => G out.X out.M' out.Z' (fun j => p.2 (out.T + j))) ∂(stepMeasure M) =
          ∑' x, ∑' m', q x m' * ∫⁻ p, G x m' p.1 p.2 ∂(stepMeasure m') := by
  set OA := O.toOracleAccess with hOA
  set μ := stepMeasure M with hμ
  -- the off-range part is null
  have hoff : μ {p : ℕ × (ℕ → Bool) | M ≤ p.1} = 0 := by
    rw [hμ, F10.step_apply M _ (measurableSet_le measurable_const measurable_fst)]
    refine Finset.sum_eq_zero (fun z hz => ?_)
    have : Prod.mk z ⁻¹' {p : ℕ × (ℕ → Bool) | M ≤ p.1} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_le]; exact Finset.mem_range.1 hz
    rw [this, measure_empty, mul_zero]
  have hgood : ∀ (p : ℕ × (ℕ → Bool)) out, p.1 < M → sampleOn w OA M Δ p = some out →
      out.Z' < out.M' ∧ out.M' ≤ Δ := fun p out hp h =>
    (proposition_5_4 w O hO M Δ hM hMΔ).1 p.1 hp p.2 out h
  -- the events
  let S : (SampleOut → Prop) → Set (ℕ × (ℕ → Bool)) :=
    fun P => {p | ∃ out, sampleOn w OA M Δ p = some out ∧ P out}
  have hSm : ∀ P, MeasurableSet (S P) := fun P => F10.measS w OA M Δ P
  let q : ℕ → ℕ → ℝ≥0∞ := fun x m' => μ (S fun out => out.X = x ∧ out.M' = m')
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x m' hq
    by_contra hb
    apply hq
    refine measure_mono_null (fun p hp => ?_) hoff
    obtain ⟨out, h, hX, hM'⟩ := hp
    show M ≤ p.1
    by_contra hlt
    obtain ⟨h1, h2⟩ := hgood p out (by omega) h
    exact hb ⟨by omega, by omega⟩
  · intro x
    rw [← (Aux.sample_law w O hO M Δ hM).2 x]
    have hU : sampleEvent w OA M Δ x = ⋃ m', S fun out => out.X = x ∧ out.M' = m' := by
      ext p
      simp only [sampleEvent, Set.mem_iUnion, Set.mem_ofPred_eq, S]
      constructor
      · rintro ⟨out, h, hX⟩; exact ⟨out.M', out, h, hX, rfl⟩
      · rintro ⟨m', out, h, hX, -⟩; exact ⟨out, h, hX⟩
    rw [hU, measure_iUnion]
    · intro i j hij
      rw [Function.onFun, Set.disjoint_left]
      rintro p ⟨o1, h1, -, hm1⟩ ⟨o2, h2, -, hm2⟩
      rw [h1] at h2; cases h2; exact hij (hm1.symm.trans hm2)
    · exact fun m' => hSm _
  · intro G hG
    -- shift map
    let Φ : ℕ × (ℕ → Bool) → (ℕ → Bool) := fun p =>
      match sampleOn w OA M Δ p with
      | some out => fun j => p.2 (out.T + j)
      | none => p.2
    have hsh : ∀ n : ℕ, Measurable (fun p : ℕ × (ℕ → Bool) => fun j => p.2 (n + j)) := fun n =>
      measurable_pi_lambda _ (fun j => (measurable_pi_apply (n + j)).comp measurable_snd)
    have hΦ : Measurable Φ := by
      intro A hA
      have : Φ ⁻¹' A = (⋃ n : ℕ, S (fun out => out.T = n) ∩
          {p | (fun j => p.2 (n + j)) ∈ A}) ∪ ((S fun _ => True)ᶜ ∩ {p | p.2 ∈ A}) := by
        ext p
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
          Set.mem_compl_iff, Set.mem_ofPred_eq, S, Φ]
        cases hs : sampleOn w OA M Δ p with
        | none => simp
        | some out => simp
      rw [this]
      exact (MeasurableSet.iUnion fun n => (hSm _).inter (hsh n hA)).union
        ((hSm _).compl.inter (measurable_snd hA))
    let E : ℕ × ℕ × ℕ → Set (ℕ × (ℕ → Bool)) := fun i =>
      S fun out => out.X = i.1 ∧ out.M' = i.2.1 ∧ out.Z' = i.2.2
    -- pushforward of μ restricted to a stopping event
    have hpush : ∀ P : SampleOut → Prop, ∀ g : (ℕ → Bool) → ℝ≥0∞, Measurable g →
        ∫⁻ p in S P, g (Φ p) ∂μ = μ (S P) * ∫⁻ ω, g ω ∂coinMeasure := by
      intro P g hg
      rw [← lintegral_map hg hΦ]
      have hmap : Measure.map Φ (μ.restrict (S P)) = μ (S P) • coinMeasure := by
        ext A hA
        rw [Measure.map_apply hΦ hA, Measure.restrict_apply (hΦ hA), Measure.smul_apply,
          smul_eq_mul, hμ, F10.step_apply M _ ((hΦ hA).inter (hSm P)),
          F10.step_apply M _ (hSm P), Finset.sum_mul]
        refine Finset.sum_congr rfl (fun z _ => ?_)
        have e1 : Prod.mk z ⁻¹' (Φ ⁻¹' A ∩ S P) = {ω | ω ∈ F10.secS w OA z M Δ P ∧
            ∃ n, F10.tauS w OA z M Δ ω = some n ∧ (fun j => ω (n + j)) ∈ A} := by
          ext ω
          simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, S, Φ, F10.secS,
            F10.tauS]
          change (match sampleRun w OA z M Δ ω with
            | some out => fun j => ω (out.T + j) | none => ω) ∈ A ∧
              (∃ out, sampleRun w OA z M Δ ω = some out ∧ P out) ↔ _
          cases hs : sampleRun w OA z M Δ ω with
          | none => simp
          | some out => simp [and_comm]
        have e2 : Prod.mk z ⁻¹' S P = F10.secS w OA z M Δ P := by
          ext ω; rfl
        rw [e1, e2, (F10.stopS w OA z M Δ P A hA).2, mul_assoc]
      rw [hmap, lintegral_smul_measure, smul_eq_mul]
    -- pointwise decomposition
    have hpt : ∀ p, (match sampleOn w OA M Δ p with
        | none => 0
        | some out => G out.X out.M' out.Z' (fun j => p.2 (out.T + j))) =
        ∑' i, (E i).indicator (fun p => G i.1 i.2.1 i.2.2 (Φ p)) p := by
      intro p
      cases hs : sampleOn w OA M Δ p with
      | none =>
        symm; refine ENNReal.tsum_eq_zero.2 (fun i => Set.indicator_of_notMem ?_ _)
        rintro ⟨out, h, -⟩; rw [hs] at h; cases h
      | some out =>
        simp only
        rw [tsum_eq_single (out.X, out.M', out.Z')]
        · rw [Set.indicator_of_mem (show p ∈ E (out.X, out.M', out.Z') from ⟨out, hs, rfl, rfl, rfl⟩)]
          simp only [Φ, hs]
        · intro i hi
          refine Set.indicator_of_notMem ?_ _
          rintro ⟨o, h, h1, h2, h3⟩
          rw [hs] at h; cases h
          exact hi (by rw [h1, h2, h3])
    rw [lintegral_congr hpt, lintegral_tsum (f := fun i p =>
      (E i).indicator (fun p => G i.1 i.2.1 i.2.2 (Φ p)) p) (fun i =>
      (((hG _ _ _).comp hΦ).indicator (hSm _)).aemeasurable)]
    have hterm : ∀ i : ℕ × ℕ × ℕ, ∫⁻ p, (E i).indicator (fun p => G i.1 i.2.1 i.2.2 (Φ p)) p ∂μ
        = μ (E i) * ∫⁻ ω, G i.1 i.2.1 i.2.2 ω ∂coinMeasure := fun i => by
      rw [lintegral_indicator (hSm _)]; exact hpush _ _ (hG _ _ _)
    rw [tsum_congr hterm]
    rw [ENNReal.tsum_prod']
    refine tsum_congr (fun x => ?_)
    rw [ENNReal.tsum_prod']
    refine tsum_congr (fun m' => ?_)
    rw [tsum_eq_sum (s := Finset.range m')]
    · rw [F10.lint_step m' (G x m') (hG x m'), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun z' hz' => ?_)
      rw [(proposition_5_4 w O hO M Δ hM hMΔ).2 x m' z' (Finset.mem_range.1 hz'), div_eq_mul_inv,
        mul_assoc]
    · intro z' hz'
      have : μ (S fun out => out.X = x ∧ out.M' = m' ∧ out.Z' = z') = 0 := by
        refine measure_mono_null (fun p hp => ?_) hoff
        obtain ⟨out, h, -, hM', hZ'⟩ := hp
        show M ≤ p.1
        by_contra hlt
        obtain ⟨h1, -⟩ := hgood p out (by omega) h
        exact hz' (Finset.mem_range.2 (by omega))
      rw [this, zero_mul]

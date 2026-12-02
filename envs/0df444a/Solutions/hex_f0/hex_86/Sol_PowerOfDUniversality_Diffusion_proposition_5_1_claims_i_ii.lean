-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_claims_i_ii
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:07:29.78398+00:00
-- url     : https://prove2.me/submissions/efc4d7d2-9f71-4fd2-906d-613e3fcb6642
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_bc.hex_d1.Def_PowerOfDUniversality_Diffusion_HalfinWhitt
import Theorems.hex_a3.hex_f9.Thm_PowerOfDUniversality_Diffusion_cjsq_l1_bound
import Theorems.hex_54.hex_b1.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_claim_i_mjsq_close
import Theorems.hex_22.hex_e0.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_mjsq_overflow
import Theorems.hex_e1.hex_05.Thm_PowerOfDUniversality_Diffusion_proposition_5_1_jsq_tail

open MeasureTheory Filter Topology
open scoped ENNReal NNReal



namespace PowerOfDUniversality.Diffusion.ClaimsAux

open PowerOfDUniversality.Diffusion BellWilliams2001.ThresholdPolicy

/-- A mark in the support of the mark law. -/
def ValidMark (N : ℕ) (m : Mark) : Prop :=
  (m.arrival = true → m.sample ⊆ Finset.Icc 1 N ∧ m.sample.Nonempty) ∧
  (m.arrival = false → 1 ≤ m.pos ∧ m.pos ≤ N)


lemma jsqd_mem (N : ℕ) (m : Mark) (hm : ValidMark N m) (ha : m.arrival = true) :
    1 ≤ jsqdPosition m ∧ jsqdPosition m ≤ N := by
  obtain ⟨hsub, hne⟩ := hm.1 ha
  have hmem : jsqdPosition m ∈ m.sample := by
    unfold jsqdPosition
    have := Nat.sInf_mem (s := (m.sample : Set ℕ)) (by exact_mod_cast hne)
    exact_mod_cast this
  exact Finset.mem_Icc.mp (hsub hmem)

lemma markLaw_prob (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (markLaw N d lam) := by
  constructor
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show ((N.choose d : ℕ) : ℝ) * (lam / (lam + N) / (N.choose d)) + (N : ℝ) * (1 / (lam + N)) = 1
    by field_simp]
  simp

lemma expMeasure_Iio (ρ : ℝ) : ProbabilityTheory.expMeasure ρ (Set.Iio 0) = 0 := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl

lemma markLaw_invalid (N d : ℕ) (lam : ℝ) (hd1 : 1 ≤ d) :
    markLaw N d lam {m | ¬ ValidMark N m} = 0 := by
  have hmeas : MeasurableSet {m : Mark | ¬ ValidMark N m} := MeasurableSpace.measurableSet_top
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  rw [add_eq_zero]
  constructor
  · apply Finset.sum_eq_zero
    intro S hS
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_ofPred_eq, not_not]
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun _ => ⟨hS.1, ?_⟩, fun h => absurd h (by simp)⟩
    rw [← Finset.card_pos, hS.2]; omega
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_ofPred_eq, not_not]
    rw [Finset.mem_Icc] at hk
    exact ⟨fun h => absurd h (by simp), fun _ => hk⟩

section Sys

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
  {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}

lemma sys_probs (h : IsJSQdSystem P N d lam b Q₀ E M) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam + N)) ∧
      IsProbabilityMeasure (markLaw N d lam) := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith [h.lam_nonneg]),
    markLaw_prob N d lam hN h.d_le_N h.lam_nonneg⟩

lemma law_EM (h : IsJSQdSystem P N d lam b Q₀ E M) :
    P.map (fun ω => (E ω, M ω)) =
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N)).prod
        (Measure.infinitePi fun _ : ℕ => markLaw N d lam) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have := h.isProb
  have hm : Measurable (fun ω => (Q₀ ω, E ω, M ω)) :=
    h.meas_init.prodMk (h.meas_clock.prodMk h.meas_marks)
  have : (fun ω => (E ω, M ω)) = Prod.snd ∘ (fun ω => (Q₀ ω, E ω, M ω)) := rfl
  rw [this, ← Measure.map_map measurable_snd hm, h.law, Measure.map_snd_prod]
  have : (P.map Q₀) Set.univ = 1 := by
    rw [Measure.map_apply h.meas_init MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [this, one_smul]
lemma ae_valid (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ r, ValidMark N (M ω r) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hlaw := law_EM h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hmeasf : Measurable (fun x : (ℕ → ℝ) × (ℕ → Mark) => x.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} :=
    hmeasf (MeasurableSpace.measurableSet_top (s := {m : Mark | ¬ ValidMark N m}))
  have : P {ω | ¬ ValidMark N (M ω r)} = 0 := by
    have e1 : {ω | ¬ ValidMark N (M ω r)} =
        (fun ω => (E ω, M ω)) ⁻¹' {x | ¬ ValidMark N (x.2 r)} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} =
        Set.univ ×ˢ {m : ℕ → Mark | ¬ ValidMark N (m r)} := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => markLaw N d lam)
        {m : ℕ → Mark | ¬ ValidMark N (m r)} = 0 := by
      have e3 : {m : ℕ → Mark | ¬ ValidMark N (m r)} =
          (fun m => m r) ⁻¹' {m | ¬ ValidMark N m} := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) MeasurableSpace.measurableSet_top,
        Measure.infinitePi_map_eval, markLaw_invalid N d lam h.one_le_d]
    rw [this, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  simpa using hω
end Sys

lemma eventually_n_le (n : ℕ → ℕ) (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    ∀ᶠ N in atTop, n N + 1 ≤ N := by
  have h1 : ∀ᶠ N in atTop, (n N : ℝ) / Real.sqrt N < 1 / 2 :=
    hn (Iio_mem_nhds (by norm_num))
  filter_upwards [h1, eventually_ge_atTop 4] with N hN h4
  have hs : 2 ≤ Real.sqrt N := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h4)
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hlt : (n N : ℝ) < Real.sqrt N / 2 := by
    rw [div_lt_iff₀ (by linarith)] at hN; linarith
  have : (n N : ℝ) + 1 ≤ N := by nlinarith
  exact_mod_cast this

theorem claims (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) := by
  have hA := proposition_5_1_claim_i_mjsq_close β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn
  have hC := proposition_5_1_jsq_tail β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq
  intro t ht ε hε
  have hB := proposition_5_1_mjsq_overflow β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn t ht
  set δ : ℝ := ε / (4 * (2 * k + 1)) with hδ
  have hδpos : 0 < δ := by positivity
  have hA' := hA t ht δ hδpos
  have hC' := hC t ht (ε / 4) (by positivity)
  -- the paths
  set K : ∀ N, Ω N → ℝ → ℕ := fun N ω s => (renewalCount (partialSum (E N ω)) s).toNat with hKdef
  set XC := fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω)
  set XJ := fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)
  set XM := fun N ω => diffusionProcessRule b N (mjsqPosition (n N)) (Q₀ N ω) (E N ω) (M N ω)
  set XT := fun N ω s i => if i ≤ k then
        diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω) s i else 0
  set SA := fun N => {ω | ENNReal.ofReal δ ≤ PowerOfDUniversality.Fluid.supDistL1 (XM N ω) (XJ N ω) t}
  set SB := fun N => {ω | ∃ s ∈ Set.Icc 0 t, 1 ≤ lossAfterRule b N (mjsqPosition (n N))
      (Q₀ N ω) (M N ω) (K N ω s)}
  set SC := fun N => {ω | ENNReal.ofReal (ε / 4) ≤
      PowerOfDUniversality.Fluid.supDistL1 (XJ N ω) (XT N ω) t}
  have hlim : Tendsto (fun N => P N (SA N) + P N (SB N) + P N (SC N)) atTop (𝓝 0) := by
    have := (hA'.add hB).add hC'
    rw [add_zero, add_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hseq.system, eventually_n_le n hn] with N hS hnN
  set Bad := {ω | ¬ ∀ r, ValidMark N (M N ω r)}
  have hBad : P N Bad = 0 := ae_iff.mp (ae_valid hS)
  have hsub : {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1 (XC N ω) (XJ N ω) t} ⊆
      ((Bad ∪ SA N) ∪ SB N) ∪ SC N := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, not_or] at hcon
    obtain ⟨⟨⟨hbad, hAω⟩, hBω⟩, hCω⟩ := hcon
    have hval : ∀ r, ValidMark N (M N ω r) := by
      by_contra h; exact hbad h
    simp only [SA, SC, Set.mem_ofPred_eq, not_le] at hAω hCω
    simp only [SB, Set.mem_ofPred_eq, not_exists, not_and, not_le] at hBω
    simp only [Set.mem_ofPred_eq] at hω
    have hbound : PowerOfDUniversality.Fluid.supDistL1 (XC N ω) (XJ N ω) t ≤
        ((2 * k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ + 2 * ENNReal.ofReal (ε / 4) := by
      unfold PowerOfDUniversality.Fluid.supDistL1
      refine iSup₂_le fun s hs => ?_
      have hM' : ∀ r, 1 ≤ r → r ≤ K N ω s →
          ((M N ω r).arrival = true → 1 ≤ jsqPosition (M N ω r) ∧
            jsqPosition (M N ω r) ≤ jsqndPosition (n N) (M N ω r) ∧
            jsqndPosition (n N) (M N ω r) ≤ mjsqPosition (n N) (M N ω r) ∧
            mjsqPosition (n N) (M N ω r) ≤ N) ∧
          ((M N ω r).arrival = false → 1 ≤ (M N ω r).pos ∧ (M N ω r).pos ≤ N) := by
        intro r _ _
        refine ⟨fun ha => ?_, fun hd => (hval r).2 hd⟩
        have hj := jsqd_mem N _ (hval r) ha
        simp only [jsqPosition, mjsqPosition, jsqndPosition]
        refine ⟨le_rfl, ?_, ?_, hnN⟩ <;> split_ifs <;> omega
      have hlb := cjsq_l1_bound b N jsqPosition (jsqndPosition (n N)) (mjsqPosition (n N))
        (Q₀ N ω) (hS.init_occ ω) (M N ω) (K N ω s) hM' k (by omega)
      have hL : lossAfterRule b N (mjsqPosition (n N)) (Q₀ N ω) (M N ω) (K N ω s) = 0 := by
        have := hBω s hs; omega
      rw [hL] at hlb
      simp only [Nat.cast_zero, zero_div, ENNReal.ofReal_zero, add_zero] at hlb
      have h1 : PowerOfDUniversality.Fluid.l1dist (XM N ω s) (XJ N ω s) ≤ ENNReal.ofReal δ :=
        le_trans (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) =>
          PowerOfDUniversality.Fluid.l1dist (XM N ω s) (XJ N ω s)) s hs) hAω.le
      have h2 : PowerOfDUniversality.Fluid.l1dist (XJ N ω s) (XT N ω s) ≤ ENNReal.ofReal (ε / 4) :=
        le_trans (le_iSup₂ (f := fun s (_ : s ∈ Set.Icc 0 t) =>
          PowerOfDUniversality.Fluid.l1dist (XJ N ω s) (XT N ω s)) s hs) hCω.le
      calc PowerOfDUniversality.Fluid.l1dist (XC N ω s) (XJ N ω s)
          ≤ _ := hlb
        _ ≤ ((2 * k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ + 2 * ENNReal.ofReal (ε / 4) :=
          add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)
    have heq : ((2 * k + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal δ + 2 * ENNReal.ofReal (ε / 4) =
        ENNReal.ofReal (3 * ε / 4) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      rw [hδ]
      push_cast
      field_simp
      ring
    rw [heq] at hbound
    have := hω.trans hbound
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    linarith
  calc P N {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1 (XC N ω) (XJ N ω) t}
      ≤ P N (((Bad ∪ SA N) ∪ SB N) ∪ SC N) := measure_mono hsub
    _ ≤ P N (Bad ∪ SA N) + P N (SB N) + P N (SC N) := by
      refine (measure_union_le _ _).trans ?_
      gcongr
      exact measure_union_le _ _
    _ ≤ P N (SA N) + P N (SB N) + P N (SC N) := by
      have : P N (Bad ∪ SA N) ≤ P N (SA N) :=
        (measure_union_le _ _).trans (by rw [hBad, zero_add])
      gcongr

end PowerOfDUniversality.Diffusion.ClaimsAux

open PowerOfDUniversality.Diffusion in
theorem solution (β : ℝ) (hβ : 0 < β) (b : ℕ∞) (hb : 2 ≤ b) (k : ℕ)
    (hk : 2 ≤ k) (ν : Measure (Fin k → ℝ)) (hJSQ : JSQDiffusionLimitStatement β b k ν)
    (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type} [∀ N, MeasurableSpace (Ω N)]
    (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ) (E : ∀ N, Ω N → ℕ → ℝ)
    (M : ∀ N, Ω N → ℕ → Mark)
    (hseq : IsHWSequence β b k ν (fun N => N) d lam P Q₀ E M) (n : ℕ → ℕ)
    (hn : Tendsto (fun N : ℕ => (n N : ℝ) / Real.sqrt N) atTop (𝓝 0)) :
    CloseInProb P
      (fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N jsqPosition (Q₀ N ω) (E N ω) (M N ω)) :=
  PowerOfDUniversality.Diffusion.ClaimsAux.claims β hβ b hb k hk ν hJSQ d lam P Q₀ E M hseq n hn

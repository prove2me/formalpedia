-- Prove2me | solution 1 for EthierKurtz.levy_type_rcll_unique_of_local
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:43:21.214238+00:00
-- url     : https://prove2.me/submissions/888d78db-6521-4408-ab4d-56ddbdbd3fff

import Definitions.hex_0a.hex_c5.Def_EthierKurtz_JL_support_kernels
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
lemma sh_zero {β : Type*} (g : ℝ≥0 × (E d) → β) : sh 0 g = g := by funext z; simp [sh]
noncomputable def stR (σ : (ℚ≥0 → E d) → ℝ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := st (σ π) π
noncomputable def θR (σ : (ℚ≥0 → E d) → ℝ≥0) (π : ℚ≥0 → E d) : ℚ≥0 → E d := θ (σ π) π
lemma measurable_stR {σ : (ℚ≥0 → E d) → ℝ≥0} (hσ : Measurable σ) : Measurable (stR σ) := by
  have := (measurable_st (d := d)).comp (hσ.prodMk measurable_id)
  exact this
lemma measurable_θR {σ : (ℚ≥0 → E d) → ℝ≥0} (hσ : Measurable σ) : Measurable (θR σ) := by
  have := (measurable_θ (d := d)).comp (hσ.prodMk measurable_id)
  exact this
lemma st_st_of_le {π : ℚ≥0 → E d} (hπ : π ∈ Good) {u t : ℝ≥0} (h : u ≤ t) : st u (st t π) = st u π := by
  funext q
  show R (st t π) (min (q : ℝ≥0) u) = R π (min (q : ℝ≥0) u)
  rw [R_st hπ, min_eq_left ((min_le_right _ _).trans h)]
lemma θ_st_of_lt {π : ℚ≥0 → E d} (hπ : π ∈ Good) {u t s' : ℝ≥0} (h : u + s' < t) {q : ℚ≥0}
    (hq : (q : ℝ≥0) ≤ s') : θ u (st t π) q = θ u π q := by
  show R (st t π) (u + (q : ℝ≥0)) = R π (u + (q : ℝ≥0))
  rw [R_st hπ, min_eq_left (le_of_lt (lt_of_le_of_lt (add_le_add le_rfl hq) h))]
section cond
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
  (hreg : Reg a b ν) {L : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L] (hgood : ∀ᵐ π ∂L, π ∈ Good)
  (hmp : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L Rp f (Lop a b ν f))
  {σ : (ℚ≥0 → E d) → ℝ≥0} (hσ : IsRule σ) {T : ℝ≥0} (hσT : ∀ π, σ π ≤ T)
noncomputable abbrev ηc (σ : (ℚ≥0 → E d) → ℝ≥0) (L : Measure (ℚ≥0 → E d)) [IsProbabilityMeasure L] :
    Kernel (ℚ≥0 → E d) (ℚ≥0 → E d) :=
  condDistrib (θR σ) (stR σ) L
include hσ in
lemma joint_law : L.map (fun π => (stR σ π, θR σ π)) = (L.map (stR σ)) ⊗ₘ ηc σ L :=
  (compProd_map_condDistrib (measurable_θR hσ.meas).aemeasurable).symm
include hreg hgood hmp hσ hσT in
lemma cond_mpc1 (k : ℕ) (s' t' : ℚ≥0) (c' : CI) (hst : s' ≤ t') (hc : ∀ i, c'.2.1 i ≤ s') :
    ∀ᵐ ph ∂(L.map (stR σ)), ∫ ζ, (cylr c').indicator 1 ζ *
      mpInc (fs d k) (Lop (sh (σ ph) a) (sh (σ ph) b) (sh (σ ph) ν) (fs d k)) Rp (s' : ℝ≥0) (t' : ℝ≥0) ζ
        ∂(ηc σ L ph) = 0 := by
  have hst' : (s' : ℝ≥0) ≤ (t' : ℝ≥0) := by exact_mod_cast hst
  have hcS : ∀ i, (c'.2.1 i : ℝ≥0) ≤ (s' : ℝ≥0) := fun i => by exact_mod_cast hc i
  obtain ⟨hf1, hf2⟩ := fs_cs (d := d) k
  obtain ⟨B, hB⟩ := bound_of_cs hf1 hf2
  obtain ⟨Cg, -, hCg⟩ := hreg.bound hf1 hf2
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hC0 : 0 ≤ Cg := (abs_nonneg _).trans (hCg (0, 0))
  set f := fs d k
  set m := L.map (stR σ)
  set η := ηc σ L
  let F : (ℚ≥0 → E d) × (ℚ≥0 → E d) → ℝ := fun p => (cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) p.2 *
    mpInc f (Lop (sh (σ p.1) a) (sh (σ p.1) b) (sh (σ p.1) ν) f) Rp (s' : ℝ≥0) (t' : ℝ≥0) p.2
  have hFm : Measurable F := by
    refine ((measurable_one.indicator (measurableSet_cyl c')).comp measurable_snd).mul ?_
    have h1 : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (σ p.1, p.2)) :=
      (hσ.meas.comp measurable_fst).prodMk measurable_snd
    have := (measurable_mpInc_sh hreg hf1 (s' : ℝ≥0) (t' : ℝ≥0)).comp h1
    exact this
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = B + B + Cg * ((t' : ℝ≥0) - (s' : ℝ≥0)) := ⟨_, rfl⟩
  have hCsh : ∀ (u : ℝ≥0) z, |Lop (sh u a) (sh u b) (sh u ν) f z| ≤ Cg := fun u z => by
    rw [Lop_sh]; exact hCg _
  have hFK : ∀ p, |F p| ≤ K := fun p => by
    simp only [F]
    rw [abs_mul]
    have h1 : |(cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) p.2| ≤ 1 := by
      by_cases h : p.2 ∈ cylr c' <;> simp [h]
    have h2 := abs_mpInc_le (X := Rp) hB (hCsh (σ p.1)) hst' p.2
    rw [hKdef]
    nlinarith [abs_nonneg ((cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) p.2),
      abs_nonneg (mpInc f (Lop (sh (σ p.1) a) (sh (σ p.1) b) (sh (σ p.1) ν) f) Rp (s' : ℝ≥0) (t' : ℝ≥0) p.2)]
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hFK (0, 0))
  have hgm : Measurable (fun ph => ∫ ζ, F (ph, ζ) ∂(η ph)) :=
    (hFm.stronglyMeasurable.integral_kernel_prod_right' (κ := η)).measurable
  have hgK : ∀ ph, |∫ ζ, F (ph, ζ) ∂(η ph)| ≤ K := fun ph => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := K) (ae_of_all _ fun ζ => ?_)).trans (by simp)
    rw [Real.norm_eq_abs]; exact hFK _
  have hint : Integrable (fun ph => ∫ ζ, F (ph, ζ) ∂(η ph)) m :=
    Integrable.of_bound hgm.aestronglyMeasurable K (ae_of_all _ fun ph => by
      rw [Real.norm_eq_abs]; exact hgK ph)
  have hae : (fun ph => ∫ ζ, F (ph, ζ) ∂(η ph)) =ᵐ[m] 0 := by
    refine ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite (fun A _ _ => hint.integrableOn) ?_
    intro A hA _
    have hAm : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
        A.indicator (1 : (ℚ≥0 → E d) → ℝ) p.1 * F p) :=
      ((measurable_one.indicator hA).comp measurable_fst).mul hFm
    have hAint : Integrable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => A.indicator (1 : (ℚ≥0 → E d) → ℝ) p.1 * F p)
        (m ⊗ₘ η) := by
      refine Integrable.of_bound hAm.aestronglyMeasurable K (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |A.indicator (1 : (ℚ≥0 → E d) → ℝ) p.1| ≤ 1 := by
        by_cases h : p.1 ∈ A <;> simp [h]
      nlinarith [hFK p, abs_nonneg (A.indicator (1 : (ℚ≥0 → E d) → ℝ) p.1), abs_nonneg (F p)]
    calc ∫ ph in A, ∫ ζ, F (ph, ζ) ∂(η ph) ∂m
        = ∫ ph, ∫ ζ, A.indicator (1 : (ℚ≥0 → E d) → ℝ) ph * F (ph, ζ) ∂(η ph) ∂m := by
          rw [← integral_indicator hA]
          congr 1; funext ph
          rw [integral_const_mul]
          by_cases h : ph ∈ A <;> simp [h]
      _ = ∫ p, A.indicator (1 : (ℚ≥0 → E d) → ℝ) p.1 * F p ∂(m ⊗ₘ η) :=
          (Measure.integral_compProd hAint).symm
      _ = ∫ π, A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ π) * F (stR σ π, θR σ π) ∂L := by
          rw [← joint_law hσ, integral_map ((measurable_stR hσ.meas).prodMk (measurable_θR hσ.meas)).aemeasurable
            hAm.aestronglyMeasurable]
      _ = ∫ π, (A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ π) * (cylr c').indicator 1 (θR σ π)) *
            mpInc f (Lop a b ν f) Rp (σ π + (s' : ℝ≥0)) (σ π + (t' : ℝ≥0)) π ∂L := by
          refine integral_congr_ae ?_
          filter_upwards [hgood] with π hπ
          simp only [F, stR, θR]
          rw [hσ.self hπ, mul_assoc]
          congr 2
          have hsh := mpInc_shift (a := a) (b := b) (ν := ν) (f := f) (s := 0) (ρ := σ π)
            (Y := θ (σ π) π) (Z := π) (fun v => by simp only [Rp]; rw [R_θ hπ, add_comm])
            (s' : ℝ≥0) (t' : ℝ≥0)
          rw [zero_add, sh_zero, sh_zero, sh_zero] at hsh
          rw [hsh, add_comm _ (σ π), add_comm _ (σ π)]
      _ = 0 := by
          refine opt_stop hgood hf1.continuous (hreg.meas hf1) hB hCg (hmp f hf1 hf2)
            (isRule_add_const hσ _) (isRule_add_const hσ _) (fun π => add_le_add le_rfl hst')
            (T := T + (t' : ℝ≥0)) (fun π => add_le_add (hσT π) le_rfl)
            (((measurable_one.indicator hA).comp (measurable_stR hσ.meas)).mul
              ((measurable_one.indicator (measurableSet_cyl c')).comp (measurable_θR hσ.meas)))
            (K := 1) (fun π => ?_) fun t => ⟨_, ((measurable_one.indicator hA).comp (measurable_stR hσ.meas)).mul
              ((measurable_one.indicator (measurableSet_cyl c')).comp (measurable_θR hσ.meas)), ?_⟩
          · rw [abs_mul]
            have h1 : |A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ π)| ≤ 1 := by
              by_cases h : stR σ π ∈ A <;> simp [h]
            have h2 : |(cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (θR σ π)| ≤ 1 := by
              by_cases h : θR σ π ∈ cylr c' <;> simp [h]
            nlinarith [abs_nonneg (A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ π)),
              abs_nonneg ((cylr c').indicator (1 : (ℚ≥0 → E d) → ℝ) (θR σ π))]
          · intro π hπ hlt
            have hle : σ π ≤ t := le_trans le_self_add hlt.le
            have e1 : σ (st t π) = σ π := hσ.st_eq hπ hle
            have e2 : stR σ (st t π) = stR σ π := by
              simp only [stR]; rw [e1, st_st_of_le hπ hle]
            have e3 : θR σ (st t π) ∈ cylr c' ↔ θR σ π ∈ cylr c' := by
              simp only [θR, cylr, mem_ofPred_eq]
              refine forall_congr' fun i => ?_
              rw [e1, θ_st_of_lt hπ hlt (hcS i)]
            show A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ π) * (cylr c').indicator 1 (θR σ π) =
              A.indicator (1 : (ℚ≥0 → E d) → ℝ) (stR σ (st t π)) * (cylr c').indicator 1 (θR σ (st t π))
            rw [e2]
            congr 1
            by_cases h : θR σ π ∈ cylr c'
            · rw [indicator_of_mem h, indicator_of_mem (e3.2 h)]; rfl
            · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (e3.1 h'))]
  filter_upwards [hae] with ph h
  exact h
include hreg hgood hmp hσ hσT in
theorem cond_sol : ∀ᵐ ph ∂(L.map (stR σ)), SolL a b ν (σ ph) (R ph (σ ph)) (ηc σ L ph) := by
  set m := L.map (stR σ)
  set η := ηc σ L
  have hj := joint_law (L := L) hσ
  have h1 : ∀ᵐ p ∂(m ⊗ₘ η), p.2 ∈ Good ∧ R p.2 0 = R p.1 (σ p.1) := by
    rw [← hj]
    have hms : MeasurableSet {p : (ℚ≥0 → E d) × (ℚ≥0 → E d) | p.2 ∈ Good ∧ R p.2 0 = R p.1 (σ p.1)} := by
      refine (measurableSet_Good.preimage measurable_snd).inter (measurableSet_eq_fun
        ((measurable_Rp_apply 0).comp measurable_snd) ?_)
      have hh : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (σ p.1, p.1)) :=
        (hσ.meas.comp measurable_fst).prodMk measurable_fst
      have := (measurable_R (d := d)).comp hh
      exact this
    refine (ae_map_iff ((measurable_stR hσ.meas).prodMk (measurable_θR hσ.meas)).aemeasurable hms).2 ?_
    filter_upwards [hgood] with π hπ
    refine ⟨θ_good hπ _, ?_⟩
    simp only [stR, θR]
    rw [R_θ hπ, add_zero, hσ.self hπ, R_st hπ, min_self]
  have h1' := Measure.ae_ae_of_ae_compProd h1
  have h2 : ∀ᵐ ph ∂m, ∀ (k : ℕ) (s' t' : ℚ≥0) (c' : CI), s' ≤ t' → (∀ i, c'.2.1 i ≤ s') →
      ∫ ζ, (cylr c').indicator 1 ζ *
        mpInc (fs d k) (Lop (sh (σ ph) a) (sh (σ ph) b) (sh (σ ph) ν) (fs d k)) Rp (s' : ℝ≥0) (t' : ℝ≥0) ζ
          ∂(η ph) = 0 := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro s'; rw [ae_all_iff]; intro t'
    rw [ae_all_iff]; intro c'
    by_cases hst : s' ≤ t'
    · by_cases hc : ∀ i, c'.2.1 i ≤ s'
      · filter_upwards [cond_mpc1 hreg hgood hmp hσ hσT k s' t' c' hst hc] with ph h _ _ using h
      · exact ae_of_all _ fun ph _ h => absurd h hc
    · exact ae_of_all _ fun ph h => absurd h hst
  filter_upwards [h1', h2] with ph hph1 hph2
  refine ⟨inferInstance, hph1.mono fun _ h => h.1, (init_iff _).2 ?_, fun k s' t' c' hst hc => hph2 k s' t' c' hst hc⟩
  have := ae_iff.1 (hph1.mono fun _ h => h.2)
  simpa [Rp] using this
end cond
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
lemma fs_sep {x y : E d} (h : ∀ k, fs d k x = fs d k y) : x = y := by
  by_contra hne
  have hr : 0 < dist x y := dist_pos.2 hne
  let φ : ContDiffBump x := ⟨dist x y / 3, dist x y / 2, by positivity, by linarith⟩
  have h1 : φ x = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
  have h2 : φ y = 0 := φ.zero_of_le_dist (by rw [dist_comm]; show dist x y / 2 ≤ dist x y; linarith)
  obtain ⟨k, hk⟩ := fs_approx (d := d) φ.contDiff φ.hasCompactSupport
    (show (0:ℝ) < 1 / 3 by norm_num)
  have ax := (hk x).1
  have ay := (hk y).1
  rw [h1] at ax
  rw [h2] at ay
  rw [h k] at ax
  rw [abs_le] at ax ay
  linarith [ax.1, ax.2, ay.1, ay.2]
lemma exists_lim_mono {π : ℚ≥0 → E d} (hπ : π ∈ Good) {s : ℕ → ℝ≥0} (hs : Monotone s) {T : ℝ≥0}
    (hT : ∀ n, s n ≤ T) : ∃ l, Tendsto (fun n => R π (s n)) atTop (𝓝 l) := by
  have hb : BddAbove (range s) := ⟨T, by rintro _ ⟨n, rfl⟩; exact hT n⟩
  have hlim : Tendsto s atTop (𝓝 (⨆ n, s n)) := tendsto_atTop_ciSup hs hb
  by_cases hex : ∃ n, s n = ⨆ n, s n
  · obtain ⟨n, hn⟩ := hex
    refine ⟨R π (⨆ n, s n), tendsto_const_nhds.congr' ?_⟩
    refine eventually_atTop.2 ⟨n, fun m hm => ?_⟩
    have : s m = ⨆ n, s n := le_antisymm (le_ciSup hb m) (by rw [← hn]; exact hs hm)
    show R π (⨆ n, s n) = R π (s m)
    rw [this]
  · push Not at hex
    have hlt : ∀ n, s n < ⨆ n, s n := fun n => lt_of_le_of_ne (le_ciSup hb n) (hex n)
    have hpos : 0 < ⨆ n, s n := lt_of_le_of_lt zero_le (hlt 0)
    obtain ⟨l, -, hl⟩ := R_left hπ hpos
    exact ⟨l, hl.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall hlt⟩)⟩
lemma measurable_Rτ {τ : (ℚ≥0 → E d) → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun π : ℚ≥0 → E d => R π (τ π)) := by
  have := (measurable_R (d := d)).comp (hτ.prodMk measurable_id)
  exact this
noncomputable def supR (σ : ℕ → (ℚ≥0 → E d) → ℝ≥0) (π : ℚ≥0 → E d) : ℝ≥0 := ⨆ n, σ n π
section qlc
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)}
  (hreg : Reg a b ν) {L : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L] (hgood : ∀ᵐ π ∂L, π ∈ Good)
  (hmp : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L Rp f (Lop a b ν f))
  {σ : ℕ → (ℚ≥0 → E d) → ℝ≥0} (hσ : ∀ n, IsRule (σ n)) (hmono : ∀ π, Monotone fun n => σ n π)
  {T : ℝ≥0} (hT : ∀ n π, σ n π ≤ T)
include hσ hT in
lemma isRule_supR : IsRule (supR σ) := isRule_iSup hσ hT
include hT in
lemma bdd_supR (π : ℚ≥0 → E d) : BddAbove (range fun n => σ n π) :=
  ⟨T, by rintro _ ⟨n, rfl⟩; exact hT n π⟩
include hT in
lemma le_supR (n : ℕ) (π : ℚ≥0 → E d) : σ n π ≤ supR σ π := le_ciSup (bdd_supR hT π) n
include hT in
lemma supR_le (π : ℚ≥0 → E d) : supR σ π ≤ T := ciSup_le fun n => hT n π
include hT hmono in
lemma tendsto_supR (π : ℚ≥0 → E d) : Tendsto (fun n => σ n π) atTop (𝓝 (supR σ π)) :=
  tendsto_atTop_ciSup (hmono π) (bdd_supR hT π)
include hreg hgood hmp hσ hmono hT in
lemma qlc_f {f : (E d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∀ᵐ π ∂L, f (limUnder atTop (fun n => R π (σ n π))) = f (R π (supR σ π)) := by
  set ρ := supR σ with hρdef
  have hρ : IsRule ρ := isRule_supR hσ hT
  have hσρ : ∀ n π, σ n π ≤ ρ π := le_supR hT
  have hρT : ∀ π, ρ π ≤ T := supR_le hT
  obtain ⟨B, hB⟩ := bound_of_cs hf hfc
  obtain ⟨C1, hC1, hC1b⟩ := hreg.bound hf hfc
  have hf2 : ContDiff ℝ ∞ (fun x => f x * f x) := hf.mul hf
  have hf2c : HasCompactSupport (fun x => f x * f x) := hfc.mul_left
  obtain ⟨B2, hB2⟩ := bound_of_cs hf2 hf2c
  obtain ⟨C2, hC2, hC2b⟩ := hreg.bound hf2 hf2c
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have hB20 : 0 ≤ B2 := le_trans (abs_nonneg _) (hB2 0)
  set F : ℕ → (ℚ≥0 → E d) → ℝ := fun n π => f (R π (σ n π)) with hFdef
  set Fr : (ℚ≥0 → E d) → ℝ := fun π => f (R π (ρ π)) with hFrdef
  have hFm : ∀ n, Measurable (F n) := fun n => hf.continuous.measurable.comp (measurable_Rτ (hσ n).meas)
  have hFrm : Measurable Fr := hf.continuous.measurable.comp (measurable_Rτ hρ.meas)
  set M1 : ℕ → (ℚ≥0 → E d) → ℝ := fun n π => mpInc f (Lop a b ν f) Rp (σ n π) (ρ π) π with hM1def
  set M2 : ℕ → (ℚ≥0 → E d) → ℝ := fun n π =>
    mpInc (fun x => f x * f x) (Lop a b ν (fun x => f x * f x)) Rp (σ n π) (ρ π) π with hM2def
  have hM1m : ∀ n, Measurable (M1 n) := fun n =>
    measurable_mpInc_var measurable_Rp hf.continuous (hreg.meas hf) hC1b (hσ n).meas hρ.meas
  have hM2m : ∀ n, Measurable (M2 n) := fun n =>
    measurable_mpInc_var measurable_Rp hf2.continuous (hreg.meas hf2) hC2b (hσ n).meas hρ.meas
  have hTnn : (0 : ℝ) ≤ T := T.2
  have hgap : ∀ n π, ((ρ π : ℝ≥0) : ℝ) - σ n π ≤ T := fun n π => by
    have := NNReal.coe_le_coe.2 (hρT π); linarith [(σ n π).2]
  have hM1b : ∀ n π, |M1 n π| ≤ B + B + C1 * T := fun n π => by
    have := abs_mpInc_le (X := Rp) hB hC1b (hσρ n π) π
    nlinarith [hgap n π]
  have hM2b : ∀ n π, |M2 n π| ≤ B2 + B2 + C2 * T := fun n π => by
    have := abs_mpInc_le (X := Rp) hB2 hC2b (hσρ n π) π
    nlinarith [hgap n π]
  have hO2 : ∀ n, ∫ π, M2 n π ∂L = 0 := fun n => by
    have := opt_stop hgood hf2.continuous (hreg.meas hf2) hB2 hC2b (hmp _ hf2 hf2c) (hσ n) hρ (hσρ n) hρT
      (Z := fun _ => 1) measurable_const (K := 1) (fun _ => by simp)
      (fun t => ⟨fun _ => 1, measurable_const, fun _ _ _ => rfl⟩)
    simpa using this
  have hO1 : ∀ n, ∫ π, F n π * M1 n π ∂L = 0 := fun n =>
    opt_stop hgood hf.continuous (hreg.meas hf) hB hC1b (hmp _ hf hfc) (hσ n) hρ (hσρ n) hρT
      (hFm n) (fun π => hB _) (fun t => ⟨fun π' => f (R π' (σ n π')), (hFm n), fun π hπ ht => by
        show f (R π (σ n π)) = f (R (st t π) (σ n (st t π)))
        rw [(hσ n).st_eq hπ ht.le, R_st hπ, min_eq_left ht.le]⟩)
  set g : ℕ → (ℚ≥0 → E d) → ℝ := fun n π => (Fr π - F n π) ^ 2 with hgdef
  set D : ℕ → (ℚ≥0 → E d) → ℝ := fun n π => M2 n π - 2 * (F n π * M1 n π) with hDdef
  have hint : ∀ (W : (ℚ≥0 → E d) → ℝ) (K : ℝ), Measurable W → (∀ π, |W π| ≤ K) → Integrable W L :=
    fun W K hW hWK => Integrable.of_bound hW.aestronglyMeasurable K
      (ae_of_all _ fun π => by rw [Real.norm_eq_abs]; exact hWK π)
  have hgm : ∀ n, Measurable (g n) := fun n => (hFrm.sub (hFm n)).pow_const 2
  have hDm : ∀ n, Measurable (D n) := fun n => (hM2m n).sub (measurable_const.mul ((hFm n).mul (hM1m n)))
  have hD0 : ∀ n, ∫ π, D n π ∂L = 0 := fun n => by
    have i1 : Integrable (M2 n) L := hint _ _ (hM2m n) (hM2b n)
    have i2 : Integrable (fun π => F n π * M1 n π) L :=
      hint _ (B * (B + B + C1 * T)) ((hFm n).mul (hM1m n)) (fun π => by
        rw [abs_mul]; exact mul_le_mul (hB _) (hM1b n π) (abs_nonneg _) hB0)
    have i3 : Integrable (fun π => 2 * (F n π * M1 n π)) L := i2.const_mul 2
    have e : ∫ π, D n π ∂L = ∫ π, M2 n π ∂L - ∫ π, 2 * (F n π * M1 n π) ∂L := integral_sub i1 i3
    rw [e, integral_const_mul, hO2 n, hO1 n]
    simp
  have hid : ∀ n π, g n π - D n π =
      PI (Lop a b ν (fun x => f x * f x)) Rp (σ n π) (ρ π) π -
        2 * (F n π * PI (Lop a b ν f) Rp (σ n π) (ρ π) π) := fun n π => by
    simp only [hgdef, hDdef, hM1def, hM2def, hFdef, hFrdef, mpInc, Rp]
    ring
  set K0 := C2 + 2 * (B * C1) with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hdiff_b : ∀ n π, |g n π - D n π| ≤ K0 * (((ρ π : ℝ≥0) : ℝ) - σ n π) := fun n π => by
    rw [hid]
    have e1 := abs_PI_le _ (Rp (d := d)) hC2b (hσρ n π) π
    have e2 := abs_PI_le _ (Rp (d := d)) hC1b (hσρ n π) π
    have e3 := hB (R π (σ n π))
    have hg0 : (0 : ℝ) ≤ ((ρ π : ℝ≥0) : ℝ) - σ n π := by
      have := NNReal.coe_le_coe.2 (hσρ n π); linarith
    calc |PI (Lop a b ν (fun x => f x * f x)) Rp (σ n π) (ρ π) π -
          2 * (F n π * PI (Lop a b ν f) Rp (σ n π) (ρ π) π)|
        ≤ |PI (Lop a b ν (fun x => f x * f x)) Rp (σ n π) (ρ π) π| +
          2 * (|F n π| * |PI (Lop a b ν f) Rp (σ n π) (ρ π) π|) := by
          rw [← abs_mul, show (2 : ℝ) * |F n π * PI (Lop a b ν f) Rp (σ n π) (ρ π) π| =
            |2 * (F n π * PI (Lop a b ν f) Rp (σ n π) (ρ π) π)| by rw [abs_mul]; norm_num]
          exact abs_sub _ _
      _ ≤ C2 * (((ρ π : ℝ≥0) : ℝ) - σ n π) + 2 * (B * (C1 * (((ρ π : ℝ≥0) : ℝ) - σ n π))) := by
          gcongr
      _ = K0 * (((ρ π : ℝ≥0) : ℝ) - σ n π) := by rw [hK0]; ring
  have hgb : ∀ n π, |g n π| ≤ (2 * B) ^ 2 := fun n π => by
    show |(Fr π - F n π) ^ 2| ≤ (2 * B) ^ 2
    rw [abs_pow]
    have : |Fr π - F n π| ≤ 2 * B := by
      have := abs_sub (Fr π) (F n π); linarith [hB (R π (ρ π)), hB (R π (σ n π))]
    exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have hDb : ∀ n π, |D n π| ≤ B2 + B2 + C2 * T + 2 * (B * (B + B + C1 * T)) := fun n π => by
    show |M2 n π - 2 * (F n π * M1 n π)| ≤ _
    have h1 := abs_sub (M2 n π) (2 * (F n π * M1 n π))
    rw [abs_mul, abs_mul, abs_two] at h1
    have h2 := mul_le_mul (hB (R π (σ n π))) (hM1b n π) (abs_nonneg _) hB0
    have h3 := hM2b n π
    have h4 : |F n π| * |M1 n π| ≤ B * (B + B + C1 * T) := h2
    linarith
  have hgD : ∀ n, ∫ π, g n π ∂L = ∫ π, (g n π - D n π) ∂L := fun n => by
    rw [integral_sub (hint _ _ (hgm n) (hgb n)) (hint _ _ (hDm n) (hDb n)), hD0 n, sub_zero]
  have hlim0 : Tendsto (fun n => ∫ π, g n π ∂L) atTop (𝓝 0) := by
    simp_rw [hgD]
    have : Tendsto (fun n => ∫ π, (g n π - D n π) ∂L) atTop (𝓝 (∫ π, (0 : ℝ) ∂L)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => K0 * T)
        (fun n => ((hgm n).sub (hDm n)).aestronglyMeasurable) (integrable_const _)
        (fun n => ae_of_all _ fun π => ?_) (ae_of_all _ fun π => ?_)
      · rw [Real.norm_eq_abs]
        exact (hdiff_b n π).trans (mul_le_mul_of_nonneg_left (hgap n π) hK00)
      · have ht := tendsto_supR hmono hT π
        have ht' : Tendsto (fun n => K0 * (((ρ π : ℝ≥0) : ℝ) - σ n π)) atTop (𝓝 0) := by
          have : Tendsto (fun n => ((σ n π : ℝ≥0) : ℝ)) atTop (𝓝 ((ρ π : ℝ≥0) : ℝ)) :=
            (NNReal.continuous_coe.tendsto _).comp ht
          have := (tendsto_const_nhds (x := ((ρ π : ℝ≥0) : ℝ))).sub this
          simpa using this.const_mul K0
        refine squeeze_zero_norm (fun n => ?_) ht'
        rw [Real.norm_eq_abs]; exact hdiff_b n π
    simpa using this
  set ℓ : (ℚ≥0 → E d) → E d := fun π => limUnder atTop (fun n => R π (σ n π)) with hℓ
  have hconv : ∀ᵐ π ∂L, Tendsto (fun n => g n π) atTop (𝓝 ((Fr π - f (ℓ π)) ^ 2)) := by
    filter_upwards [hgood] with π hπ
    have hl := tendsto_nhds_limUnder (exists_lim_mono hπ (hmono π) (fun n => hT n π))
    have := (hf.continuous.tendsto _).comp hl
    exact ((tendsto_const_nhds.sub this).pow 2)
  have hgl_m : AEStronglyMeasurable (fun π => (Fr π - f (ℓ π)) ^ 2) L :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (hgm n).aestronglyMeasurable) hconv
  have hlim1 : Tendsto (fun n => ∫ π, g n π ∂L) atTop (𝓝 (∫ π, (Fr π - f (ℓ π)) ^ 2 ∂L)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2 * B) ^ 2)
      (fun n => (hgm n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun π => ?_) hconv
    rw [Real.norm_eq_abs]
    exact hgb n π
  have hz : ∫ π, (Fr π - f (ℓ π)) ^ 2 ∂L = 0 := tendsto_nhds_unique hlim1 hlim0
  have hgl_int : Integrable (fun π => (Fr π - f (ℓ π)) ^ 2) L :=
    Integrable.of_bound hgl_m ((2 * B) ^ 2) (ae_of_all _ fun π => by
      rw [Real.norm_eq_abs, abs_pow]
      have : |Fr π - f (ℓ π)| ≤ 2 * B := by
        have := abs_sub (Fr π) (f (ℓ π)); linarith [hB (R π (ρ π)), hB (ℓ π)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have := (integral_eq_zero_iff_of_nonneg (fun π => sq_nonneg _) hgl_int).1 hz
  filter_upwards [this] with π hπ
  have : (Fr π - f (ℓ π)) ^ 2 = 0 := hπ
  have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
  simp only [hFrdef] at this
  linarith
include hreg hgood hmp hσ hmono hT in
theorem qlc : ∀ᵐ π ∂L, Tendsto (fun n => R π (σ n π)) atTop (𝓝 (R π (supR σ π))) := by
  have h := ae_all_iff.2 (fun k => qlc_f hreg hgood hmp hσ hmono hT (fs_cs (d := d) k).1 (fs_cs k).2)
  filter_upwards [hgood, h] with π hπ hk
  have hl := tendsto_nhds_limUnder (exists_lim_mono hπ (hmono π) (fun n => hT n π))
  rwa [fs_sep hk] at hl
end qlc
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
structure Win (a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b : ℝ≥0 × (E d) → (E d))
    (ν : ℝ≥0 × (E d) → Measure (E d)) where
  A : ℕ → ℝ≥0
  X : ℕ → E d
  δ : ℕ → ℝ≥0
  r : ℕ → ℝ
  core : ℕ → Set (ℝ≥0 × (E d))
  κ : ℕ → ℝ≥0 × (E d) → Measure (ℚ≥0 → E d)
  core_meas : ∀ k, MeasurableSet (core k)
  cover : ∀ z, ∃ k, z ∈ core k
  spec : ∀ k z, z ∈ core k → A k ≤ z.1 ∧ z.1 < A k + δ k / 2 ∧ dist z.2 (X k) < r k / 2
  κm : ∀ k, Measurable (κ k)
  loc : ∀ k, ∃ (a' : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)) (b' : ℝ≥0 × (E d) → (E d))
    (ν' : ℝ≥0 × (E d) → Measure (E d)), Reg a' b' ν' ∧
    (∀ (t : ℝ≥0) (x : E d), A k ≤ t → t ≤ A k + δ k → ‖x - X k‖ < r k →
      a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x)) ∧
    (∀ s x, SolL a' b' ν' s x (κ k (s, x))) ∧ (∀ s x L, SolL a' b' ν' s x L → L = κ k (s, x))
section win
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)} (W : Win a b ν) (T : ℝ≥0)
open Classical in
noncomputable def Win.kof (z : ℝ≥0 × (E d)) : ℕ := Nat.find (W.cover z)
lemma Win.kof_mem (z : ℝ≥0 × (E d)) : z ∈ W.core (W.kof z) := by
  classical
  unfold Win.kof
  convert Nat.find_spec (W.cover z)
noncomputable def Win.cap (k : ℕ) (s : ℝ≥0) : ℝ≥0 := min (W.A k + W.δ k) T - s
noncomputable def Win.tau (s : ℝ≥0) (y : E d) (ζ : ℚ≥0 → E d) : ℝ≥0 :=
  ex (W.X (W.kof (s, y))) (3 * W.r (W.kof (s, y)) / 4) (W.cap T (W.kof (s, y)) s) ζ
lemma Win.measurable_tau :
    Measurable (fun p : ℝ≥0 × (E d) × (ℚ≥0 → E d) => W.tau T p.1 p.2.1 p.2.2) := by
  classical
  have hf : ∀ n, Measurable (fun p : ℝ≥0 × (E d) × (ℚ≥0 → E d) =>
      ex (W.X n) (3 * W.r n / 4) (W.cap T n p.1) p.2.2) := fun n => by
    have h1 : Measurable (fun p : ℝ≥0 × (E d) × (ℚ≥0 → E d) => (W.cap T n p.1, p.2.2)) :=
      ((measurable_const.sub measurable_id).comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)
    have := (measurable_ex (d := d) (x0 := W.X n) (c := 3 * W.r n / 4)).comp h1
    exact this
  have hp : ∀ n, MeasurableSet {p : ℝ≥0 × (E d) × (ℚ≥0 → E d) | (p.1, p.2.1) ∈ W.core n} := fun n =>
    (W.core_meas n).preimage (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have := Measurable.find hf hp (fun p => W.cover (p.1, p.2.1))
  exact this
noncomputable def Win.nx (σ : (ℚ≥0 → E d) → ℝ≥0) (π : ℚ≥0 → E d) : ℝ≥0 :=
  σ π + W.tau T (σ π) (R π (σ π)) (θ (σ π) π)
variable {σ : (ℚ≥0 → E d) → ℝ≥0} (hσ : IsRule σ)
include hσ in
lemma Win.measurable_nx : Measurable (W.nx T σ) := by
  have h1 : Measurable (fun π : ℚ≥0 → E d => (σ π, R π (σ π), θ (σ π) π)) :=
    hσ.meas.prodMk ((measurable_Rτ hσ.meas).prodMk (measurable_θR hσ.meas))
  have := (W.measurable_tau T).comp h1
  exact hσ.meas.add this
lemma Win.le_nx (π : ℚ≥0 → E d) : σ π ≤ W.nx T σ π := le_self_add
include hσ in
lemma Win.isRule_nx : IsRule (W.nx T σ) := by
  refine ⟨W.measurable_nx T hσ, fun π hπ π' hπ' h => ?_⟩
  have hs : σ π' = σ π := hσ.eq_of_agree hπ hπ' h (W.le_nx T π)
  have hy : R π' (σ π) = R π (σ π) := h _ (W.le_nx T π)
  unfold Win.nx
  rw [hs, hy]
  congr 1
  unfold Win.tau
  refine (isRule_ex _).sg _ (θ_good hπ _) _ (θ_good hπ' _) fun u hu => ?_
  rw [R_θ hπ', R_θ hπ]
  exact h _ (add_le_add le_rfl hu)
lemma Win.nx_le (hσT : ∀ π, σ π ≤ T) (π : ℚ≥0 → E d) : W.nx T σ π ≤ T := by
  unfold Win.nx Win.tau
  refine le_trans (add_le_add le_rfl (ex_le _ _)) ?_
  unfold Win.cap
  rw [add_tsub_eq_max]
  exact max_le (hσT π) (min_le_right _ _)
lemma Win.r_pos (k : ℕ) (z : ℝ≥0 × (E d)) (hz : z ∈ W.core k) : 0 < W.r k := by
  have := (W.spec k z hz).2.2
  linarith [dist_nonneg (x := z.2) (y := W.X k)]
lemma Win.lt_nx {π : ℚ≥0 → E d} (hπ : π ∈ Good) (hlt : σ π < T) : σ π < W.nx T σ π := by
  unfold Win.nx
  refine lt_add_of_pos_right _ ?_
  set k := W.kof (σ π, R π (σ π))
  have hk := W.kof_mem (σ π, R π (σ π))
  obtain ⟨h1, h2, h3⟩ := W.spec k _ hk
  have hr := W.r_pos k _ hk
  unfold Win.tau
  refine ex_pos (θ_good hπ _) ?_ ?_
  · rw [R_θ hπ, add_zero]
    exact lt_of_lt_of_le h3 (by linarith)
  · unfold Win.cap
    refine tsub_pos_of_lt (lt_min ?_ hlt)
    refine lt_of_lt_of_le h2 (add_le_add le_rfl ?_)
    exact NNReal.half_le_self _
noncomputable def Win.Φ (σ : (ℚ≥0 → E d) → ℝ≥0) (p : (ℚ≥0 → E d) × (ℚ≥0 → E d)) : ℚ≥0 → E d :=
  glue (σ p.1) p.1 (st (W.tau T (σ p.1) (R p.1 (σ p.1)) p.2) p.2)
include hσ in
lemma Win.measurable_Φ : Measurable (W.Φ T σ) := by
  have hτ : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      W.tau T (σ p.1) (R p.1 (σ p.1)) p.2) := by
    have h1 : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) => (σ p.1, R p.1 (σ p.1), p.2)) :=
      (hσ.meas.comp measurable_fst).prodMk (((measurable_Rτ hσ.meas).comp measurable_fst).prodMk
        measurable_snd)
    have := (W.measurable_tau T).comp h1
    exact this
  have h2 : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      st (W.tau T (σ p.1) (R p.1 (σ p.1)) p.2) p.2) := by
    have := (measurable_st (d := d)).comp (hτ.prodMk measurable_snd)
    exact this
  have h3 : Measurable (fun p : (ℚ≥0 → E d) × (ℚ≥0 → E d) =>
      (σ p.1, p.1, st (W.tau T (σ p.1) (R p.1 (σ p.1)) p.2) p.2)) :=
    (hσ.meas.comp measurable_fst).prodMk (measurable_fst.prodMk h2)
  have := (measurable_glue (d := d)).comp h3
  exact this
include hσ in
lemma Win.stR_nx {π : ℚ≥0 → E d} (hπ : π ∈ Good) :
    stR (W.nx T σ) π = W.Φ T σ (stR σ π, θR σ π) := by
  have hs : σ (stR σ π) = σ π := hσ.self hπ
  have hy : R (stR σ π) (σ π) = R π (σ π) := by
    unfold stR; rw [R_st hπ, min_self]
  unfold Win.Φ
  simp only
  rw [hs, hy]
  set τ := W.tau T (σ π) (R π (σ π)) (θR σ π)
  have hτ : W.nx T σ π = σ π + τ := rfl
  funext q
  show R π (min (q : ℝ≥0) (W.nx T σ π)) = (if (q : ℝ≥0) < σ π then R (stR σ π) q else
    R (st τ (θR σ π)) ((q : ℝ≥0) - σ π))
  rw [hτ]
  split_ifs with hq
  · unfold stR
    rw [R_st hπ, min_eq_left (le_add_right hq.le), min_eq_left hq.le]
  · push Not at hq
    unfold θR
    rw [R_st (θ_good hπ _), R_θ hπ]
    congr 1
    conv_lhs => rw [← add_tsub_cancel_of_le hq]
    rw [min_add_add_left]
end win
section step
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)} (W : Win a b ν) (T : ℝ≥0)
  (hreg : Reg a b ν) {L1 L2 : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L1] [IsProbabilityMeasure L2]
  (hg1 : ∀ᵐ π ∂L1, π ∈ Good) (hg2 : ∀ᵐ π ∂L2, π ∈ Good)
  (hm1 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L1 Rp f (Lop a b ν f))
  (hm2 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L2 Rp f (Lop a b ν f))
  {σ : (ℚ≥0 → E d) → ℝ≥0} (hσ : IsRule σ) (hσT : ∀ π, σ π ≤ T)
include hσ in
lemma Win.map_stR_nx {L : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L] (hg : ∀ᵐ π ∂L, π ∈ Good) :
    L.map (stR (W.nx T σ)) = ((L.map (stR σ)) ⊗ₘ ηc σ L).map (W.Φ T σ) := by
  rw [← joint_law hσ, Measure.map_map (W.measurable_Φ T hσ)
    ((measurable_stR hσ.meas).prodMk (measurable_θR hσ.meas))]
  refine Measure.map_congr ?_
  filter_upwards [hg] with π hπ
  exact W.stR_nx T hσ hπ
include hreg in
lemma Win.slice_eq {ph : ℚ≥0 → E d} (hph : σ ph ≤ T) {Q1 Q2 : Measure (ℚ≥0 → E d)}
    (h1 : SolL a b ν (σ ph) (R ph (σ ph)) Q1) (h2 : SolL a b ν (σ ph) (R ph (σ ph)) Q2) :
    Q1.map (fun ζ => st (W.tau T (σ ph) (R ph (σ ph)) ζ) ζ) =
      Q2.map (fun ζ => st (W.tau T (σ ph) (R ph (σ ph)) ζ) ζ) := by
  set k := W.kof (σ ph, R ph (σ ph))
  have hk := W.kof_mem (σ ph, R ph (σ ph))
  obtain ⟨hA, hδ, hd⟩ := W.spec k _ hk
  have hr := W.r_pos k _ hk
  obtain ⟨a', b', ν', hwr, hag, hκs, hκu⟩ := W.loc k
  have hsC : σ ph + W.cap T k (σ ph) ≤ W.A k + W.δ k := by
    unfold Win.cap
    rw [add_tsub_eq_max]
    refine max_le ?_ (min_le_left _ _)
    exact le_trans hδ.le (add_le_add le_rfl (NNReal.half_le_self _))
  have e1 := claim (c := 3 * W.r k / 4) hreg hwr (W.κm k) hκs hag (by linarith) hA hsC (hκu _ _) h1
  have e2 := claim (c := 3 * W.r k / 4) hreg hwr (W.κm k) hκs hag (by linarith) hA hsC (hκu _ _) h2
  unfold Win.tau
  exact e1.trans e2.symm
include hreg hg1 hg2 hm1 hm2 hσ hσT in
theorem Win.step (hA : L1.map (stR σ) = L2.map (stR σ)) :
    L1.map (stR (W.nx T σ)) = L2.map (stR (W.nx T σ)) := by
  rw [W.map_stR_nx T hσ hg1, W.map_stR_nx T hσ hg2, ← hA]
  set m := L1.map (stR σ)
  have c1 := cond_sol hreg hg1 hm1 hσ hσT
  have c2 := cond_sol hreg hg2 hm2 hσ hσT
  rw [← hA] at c2
  have hmT : ∀ᵐ ph ∂m, σ ph ≤ T := ae_of_all _ fun ph => hσT ph
  have hΦ := W.measurable_Φ T hσ
  ext S hS
  rw [Measure.map_apply hΦ hS, Measure.map_apply hΦ hS,
    Measure.compProd_apply (hΦ hS), Measure.compProd_apply (hΦ hS)]
  refine lintegral_congr_ae ?_
  filter_upwards [c1, c2] with ph h1 h2
  have := h1.prob
  have := h2.prob
  have e := W.slice_eq T hreg (hσT ph) h1 h2
  have hst : Measurable (fun ζ : ℚ≥0 → E d => st (W.tau T (σ ph) (R ph (σ ph)) ζ) ζ) := by
    have hτ : Measurable (fun ζ : ℚ≥0 → E d => W.tau T (σ ph) (R ph (σ ph)) ζ) := by
      have h0 : Measurable (fun ζ : ℚ≥0 → E d => (σ ph, R ph (σ ph), ζ)) :=
        measurable_const.prodMk (measurable_const.prodMk measurable_id)
      have := (W.measurable_tau T).comp h0
      exact this
    have := (measurable_st (d := d)).comp (hτ.prodMk measurable_id)
    exact this
  have hG : MeasurableSet {ζ' : ℚ≥0 → E d | glue (σ ph) ph ζ' ∈ S} := by
    have h3 : Measurable (fun ζ' : ℚ≥0 → E d => (σ ph, ph, ζ')) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    exact hS.preimage ((measurable_glue (d := d)).comp h3)
  have hset : Prod.mk ph ⁻¹' (W.Φ T σ ⁻¹' S) =
      (fun ζ : ℚ≥0 → E d => st (W.tau T (σ ph) (R ph (σ ph)) ζ) ζ) ⁻¹'
        {ζ' | glue (σ ph) ph ζ' ∈ S} := rfl
  show (ηc σ L1 ph) (Prod.mk ph ⁻¹' (W.Φ T σ ⁻¹' S)) = (ηc σ L2 ph) (Prod.mk ph ⁻¹' (W.Φ T σ ⁻¹' S))
  rw [hset, ← Measure.map_apply hst hG, ← Measure.map_apply hst hG, e]
end step
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology ContDiff
namespace LevyJL
local notation "E" d => EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
lemma IsRule.le_iff' {ρ : (ℚ≥0 → E d) → ℝ≥0} (hρ : IsRule ρ) {π : ℚ≥0 → E d} (hπ : π ∈ Good)
    (t : ℝ≥0) : ρ (st t π) ≤ t ↔ ρ π ≤ t := by
  constructor
  · intro h
    have := hρ.sg _ (st_good hπ t) π hπ fun u hu => by rw [R_st hπ, min_eq_left (hu.trans h)]
    rw [this]; exact h
  · intro h; rw [hρ.st_eq hπ h]; exact h
def Agr (L1 L2 : Measure (ℚ≥0 → E d)) (T : ℝ≥0) (σ : (ℚ≥0 → E d) → ℝ≥0) : Prop :=
  IsRule σ ∧ (∀ π, σ π ≤ T) ∧ L1.map (stR σ) = L2.map (stR σ)
section agr
variable {L1 L2 : Measure (ℚ≥0 → E d)} {T : ℝ≥0}
lemma agr_zero (hinit : L1.map (Rp 0) = L2.map (Rp 0)) : Agr L1 L2 T (fun _ => 0) := by
  refine ⟨isRule_const 0, fun _ => zero_le, ?_⟩
  have hc : Measurable (fun x : E d => (fun _ : ℚ≥0 => x)) := measurable_pi_lambda _ fun _ => measurable_id
  have e : stR (fun _ : ℚ≥0 → E d => (0 : ℝ≥0)) = (fun x : E d => (fun _ : ℚ≥0 => x)) ∘ Rp 0 := by
    funext π q
    show R π (min (q : ℝ≥0) 0) = R π 0
    rw [min_eq_right zero_le]
  rw [e, ← Measure.map_map hc (measurable_Rp_apply 0), ← Measure.map_map hc (measurable_Rp_apply 0),
    hinit]
lemma agr_max (hg1 : ∀ᵐ π ∂L1, π ∈ Good) (hg2 : ∀ᵐ π ∂L2, π ∈ Good)
    {σ1 σ2 : (ℚ≥0 → E d) → ℝ≥0} (h1 : Agr L1 L2 T σ1) (h2 : Agr L1 L2 T σ2) :
    Agr L1 L2 T (fun π => max (σ1 π) (σ2 π)) := by
  have hm := isRule_max h1.1 h2.1
  refine ⟨hm, fun π => max_le (h1.2.1 π) (h2.2.1 π), ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_stR hm.meas) hA, Measure.map_apply (measurable_stR hm.meas) hA]
  have hA1 : MeasurableSet (A ∩ {ph | σ2 ph ≤ σ1 ph}) := hA.inter (measurableSet_le h2.1.meas h1.1.meas)
  have hA2 : MeasurableSet (A ∩ {ph | σ1 ph < σ2 ph}) := hA.inter (measurableSet_lt h1.1.meas h2.1.meas)
  set G1 := stR σ1 ⁻¹' (A ∩ {ph | σ2 ph ≤ σ1 ph}) with hG1
  set G2 := stR σ2 ⁻¹' (A ∩ {ph | σ1 ph < σ2 ph}) with hG2
  have hG2m : MeasurableSet G2 := (measurable_stR h2.1.meas) hA2
  have key : ∀ L : Measure (ℚ≥0 → E d), (∀ᵐ π ∂L, π ∈ Good) →
      L (stR (fun π => max (σ1 π) (σ2 π)) ⁻¹' A) = L G1 + L G2 := by
    intro L hg
    have e1 : (stR (fun π => max (σ1 π) (σ2 π)) ⁻¹' A : Set (ℚ≥0 → E d)) =ᵐ[L]
        (G1 ∪ G2 : Set (ℚ≥0 → E d)) := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [hg] with π hπ
      have s1 : σ1 (stR σ1 π) = σ1 π := h1.1.self hπ
      have s2 : σ2 (stR σ2 π) = σ2 π := h2.1.self hπ
      have l1 : σ2 (stR σ1 π) ≤ σ1 π ↔ σ2 π ≤ σ1 π := h2.1.le_iff' hπ _
      have l2 : σ1 (stR σ2 π) < σ2 π ↔ σ1 π < σ2 π := h1.1.lt_iff hπ _
      simp only [hG1, hG2, mem_preimage, mem_union, mem_inter_iff, mem_setOf_eq, s1, s2, l1, l2]
      rcases le_or_gt (σ2 π) (σ1 π) with h | h
      · have : stR (fun π => max (σ1 π) (σ2 π)) π = stR σ1 π := by
          unfold stR; simp only [max_eq_left h]
        rw [this]; simp [h, not_lt.2 h]
      · have : stR (fun π => max (σ1 π) (σ2 π)) π = stR σ2 π := by
          unfold stR; simp only [max_eq_right h.le]
        rw [this]; simp [h, not_le.2 h]
    have e2 : L (G1 ∩ G2) = 0 := by
      refine measure_mono_null (t := {π | ¬ π ∈ Good}) ?_ (ae_iff.1 hg)
      rintro π ⟨g1, g2⟩ hπ
      have s1 : σ1 (stR σ1 π) = σ1 π := h1.1.self hπ
      have s2 : σ2 (stR σ2 π) = σ2 π := h2.1.self hπ
      have l1 : σ2 (stR σ1 π) ≤ σ1 π ↔ σ2 π ≤ σ1 π := h2.1.le_iff' hπ _
      have l2 : σ1 (stR σ2 π) < σ2 π ↔ σ1 π < σ2 π := h1.1.lt_iff hπ _
      simp only [hG1, hG2, mem_preimage, mem_inter_iff, mem_setOf_eq, s1, s2, l1, l2] at g1 g2
      exact absurd g1.2 (not_le.2 g2.2)
    rw [measure_congr e1, ← add_zero (L (G1 ∪ G2)), ← e2, measure_union_add_inter _ hG2m]
  rw [key L1 hg1, key L2 hg2]
  have q1 : L1 G1 = L2 G1 := by
    have : (L1.map (stR σ1)) (A ∩ {ph | σ2 ph ≤ σ1 ph}) = (L2.map (stR σ1)) (A ∩ {ph | σ2 ph ≤ σ1 ph}) := by
      rw [h1.2.2]
    rwa [Measure.map_apply (measurable_stR h1.1.meas) hA1,
      Measure.map_apply (measurable_stR h1.1.meas) hA1] at this
  have q2 : L1 G2 = L2 G2 := by
    have : (L1.map (stR σ2)) (A ∩ {ph | σ1 ph < σ2 ph}) = (L2.map (stR σ2)) (A ∩ {ph | σ1 ph < σ2 ph}) := by
      rw [h2.2.2]
    rwa [Measure.map_apply (measurable_stR h2.1.meas) hA2,
      Measure.map_apply (measurable_stR h2.1.meas) hA2] at this
  rw [q1, q2]
lemma tendsto_stR {σ : ℕ → (ℚ≥0 → E d) → ℝ≥0} (hmono : ∀ π, Monotone fun n => σ n π)
    (hT : ∀ n π, σ n π ≤ T) {π : ℚ≥0 → E d}
    (hq : Tendsto (fun n => R π (σ n π)) atTop (𝓝 (R π (supR σ π)))) :
    Tendsto (fun n => stR (σ n) π) atTop (𝓝 (stR (supR σ) π)) := by
  rw [tendsto_pi_nhds]
  intro q
  show Tendsto (fun n => R π (min (q : ℝ≥0) (σ n π))) atTop (𝓝 (R π (min (q : ℝ≥0) (supR σ π))))
  rcases le_or_gt (supR σ π) q with h | h
  · rw [min_eq_right h]
    refine hq.congr fun n => ?_
    rw [min_eq_right ((le_supR hT n π).trans h)]
  · rw [min_eq_left h.le]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.1 (tendsto_supR hmono hT π)).1 _ h] with n hn
    rw [min_eq_left hn.le]
lemma agr_sup {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
    {ν : ℝ≥0 × (E d) → Measure (E d)} (hreg : Reg a b ν)
    [IsProbabilityMeasure L1] [IsProbabilityMeasure L2]
    (hg1 : ∀ᵐ π ∂L1, π ∈ Good) (hg2 : ∀ᵐ π ∂L2, π ∈ Good)
    (hm1 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L1 Rp f (Lop a b ν f))
    (hm2 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L2 Rp f (Lop a b ν f))
    {σ : ℕ → (ℚ≥0 → E d) → ℝ≥0} (hmono : ∀ π, Monotone fun n => σ n π)
    (h : ∀ n, Agr L1 L2 T (σ n)) : Agr L1 L2 T (supR σ) := by
  have hσ : ∀ n, IsRule (σ n) := fun n => (h n).1
  have hT : ∀ n π, σ n π ≤ T := fun n => (h n).2.1
  have hρ := isRule_supR hσ hT
  refine ⟨hρ, supR_le hT, ?_⟩
  have hsm : Measurable (stR (d := d) (supR σ)) := measurable_stR hρ.meas
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun F => ?_
  have hlim : ∀ L : Measure (ℚ≥0 → E d), IsProbabilityMeasure L → (∀ᵐ π ∂L, π ∈ Good) →
      (∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L Rp f (Lop a b ν f)) →
      Tendsto (fun n => ∫ x, F x ∂(L.map (stR (σ n)))) atTop (𝓝 (∫ x, F x ∂(L.map (stR (supR σ))))) := by
    intro L hL hg hm
    rw [integral_map hsm.aemeasurable F.continuous.aestronglyMeasurable]
    have e : ∀ n, ∫ x, F x ∂(L.map (stR (σ n))) = ∫ π, F (stR (σ n) π) ∂L := fun n =>
      integral_map (measurable_stR (hσ n).meas).aemeasurable F.continuous.aestronglyMeasurable
    simp_rw [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖F‖)
      (fun n => (F.continuous.measurable.comp (measurable_stR (hσ n).meas)).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun π => F.norm_coe_le_norm _) ?_
    filter_upwards [qlc hreg hg hm hσ hmono hT] with π hπ
    exact (F.continuous.tendsto _).comp (tendsto_stR hmono hT hπ)
  have l1 := hlim L1 inferInstance hg1 hm1
  have l2 := hlim L2 inferInstance hg2 hm2
  simp_rw [fun n => (h n).2.2] at l1
  exact tendsto_nhds_unique l1 l2
end agr
section final
variable {a : ℝ≥0 × (E d) → (E d) →L[ℝ] (E d)} {b : ℝ≥0 × (E d) → (E d)}
  {ν : ℝ≥0 × (E d) → Measure (E d)} (W : Win a b ν)
  (hreg : Reg a b ν) {L1 L2 : Measure (ℚ≥0 → E d)} [IsProbabilityMeasure L1] [IsProbabilityMeasure L2]
  (hg1 : ∀ᵐ π ∂L1, π ∈ Good) (hg2 : ∀ᵐ π ∂L2, π ∈ Good)
  (hm1 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L1 Rp f (Lop a b ν f))
  (hm2 : ∀ f : (E d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → MPf L2 Rp f (Lop a b ν f))
  (hinit : L1.map (Rp 0) = L2.map (Rp 0))
noncomputable def rmax (σ : ℕ → (ℚ≥0 → E d) → ℝ≥0) : ℕ → (ℚ≥0 → E d) → ℝ≥0
  | 0 => σ 0
  | n + 1 => fun π => max (rmax σ n π) (σ (n + 1) π)
lemma le_rmax (σ : ℕ → (ℚ≥0 → E d) → ℝ≥0) (n : ℕ) (π : ℚ≥0 → E d) : σ n π ≤ rmax σ n π := by
  cases n with
  | zero => exact le_rfl
  | succ n => exact le_max_right _ _
lemma rmax_mono (σ : ℕ → (ℚ≥0 → E d) → ℝ≥0) (π : ℚ≥0 → E d) : Monotone fun n => rmax σ n π :=
  monotone_nat_of_le_succ fun n => le_max_left _ _
include W hreg hg1 hg2 hm1 hm2 hinit in
theorem marg_eq (T : ℝ≥0) : L1.map (Rp T) = L2.map (Rp T) := by
  set μs := L1 + L2 with hμs
  have hgs : ∀ᵐ π ∂μs, π ∈ Good := ae_add_measure_iff.2 ⟨hg1, hg2⟩
  have hTr : (0 : ℝ) ≤ T := T.2
  let Ev : ((ℚ≥0 → E d) → ℝ≥0) → ℝ := fun σ => ∫ π, ((σ π : ℝ≥0) : ℝ) ∂μs
  have hint : ∀ σ : (ℚ≥0 → E d) → ℝ≥0, Measurable σ → (∀ π, σ π ≤ T) →
      Integrable (fun π => ((σ π : ℝ≥0) : ℝ)) μs := fun σ hσ hσT =>
    Integrable.of_bound (measurable_coe_nnreal_real.comp hσ).aestronglyMeasurable (T : ℝ)
      (ae_of_all _ fun π => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast hσT π)
  have hmonoE : ∀ σ τ : (ℚ≥0 → E d) → ℝ≥0, Agr L1 L2 T σ → Agr L1 L2 T τ → (∀ π, σ π ≤ τ π) →
      Ev σ ≤ Ev τ := fun σ τ hσ hτ hle =>
    integral_mono (hint σ hσ.1.meas hσ.2.1) (hint τ hτ.1.meas hτ.2.1) fun π => by
      exact_mod_cast hle π
  set S : Set ℝ := {x | ∃ σ, Agr L1 L2 T σ ∧ x = Ev σ} with hS
  have hSne : S.Nonempty := ⟨_, fun _ => 0, agr_zero hinit, rfl⟩
  have hSb : BddAbove S := by
    refine ⟨∫ π, (T : ℝ) ∂μs, ?_⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact integral_mono (hint σ hσ.1.meas hσ.2.1) (integrable_const _) fun π => by
      exact_mod_cast hσ.2.1 π
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup hSne hSb
  choose σ hσ hσu using huS
  have hr : ∀ n, Agr L1 L2 T (rmax σ n) := by
    intro n
    induction n with
    | zero => exact hσ 0
    | succ n ih => exact agr_max hg1 hg2 ih (hσ (n + 1))
  set ρ := supR (rmax σ) with hρdef
  have hρ : Agr L1 L2 T ρ := agr_sup hreg hg1 hg2 hm1 hm2 (rmax_mono σ) hr
  have hρS : Ev ρ ∈ S := ⟨ρ, hρ, rfl⟩
  have hρle : Ev ρ ≤ sSup S := le_csSup hSb hρS
  have hρge : sSup S ≤ Ev ρ := by
    refine le_of_tendsto' hu fun n => ?_
    rw [hσu n]
    exact hmonoE _ _ (hσ n) hρ fun π =>
      (le_rmax σ n π).trans (le_supR (fun n π => (hr n).2.1 π) n π)
  have hn : Agr L1 L2 T (W.nx T ρ) :=
    ⟨W.isRule_nx T hρ.1, W.nx_le T hρ.2.1, W.step T hreg hg1 hg2 hm1 hm2 hρ.1 hρ.2.1 hρ.2.2⟩
  have hnle : Ev (W.nx T ρ) ≤ Ev ρ := le_trans (le_csSup hSb ⟨_, hn, rfl⟩) hρge
  have hdiff : ∫ π, (((W.nx T ρ π : ℝ≥0) : ℝ) - ρ π) ∂μs = 0 := by
    rw [integral_sub (hint _ hn.1.meas hn.2.1) (hint _ hρ.1.meas hρ.2.1)]
    have h1 : Ev ρ ≤ Ev (W.nx T ρ) := hmonoE _ _ hρ hn (W.le_nx T)
    show Ev (W.nx T ρ) - Ev ρ = 0
    linarith
  have hnn : ∀ π, (0 : ℝ) ≤ ((W.nx T ρ π : ℝ≥0) : ℝ) - ρ π := fun π => by
    have := NNReal.coe_le_coe.2 (W.le_nx T (σ := ρ) π); linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn
    ((hint _ hn.1.meas hn.2.1).sub (hint _ hρ.1.meas hρ.2.1))).1 hdiff
  have hρT : ∀ᵐ π ∂μs, ρ π = T := by
    filter_upwards [hae, hgs] with π h0 hπ
    have h0' : ((W.nx T ρ π : ℝ≥0) : ℝ) - ρ π = 0 := h0
    by_contra hne
    have hlt := W.lt_nx T hπ (lt_of_le_of_ne (hρ.2.1 π) hne)
    have := NNReal.coe_lt_coe.2 hlt
    linarith
  have hρT' := ae_add_measure_iff.1 hρT
  have hfin : ∀ L : Measure (ℚ≥0 → E d), (∀ᵐ π ∂L, π ∈ Good) → (∀ᵐ π ∂L, ρ π = T) →
      L.map (Rp T) = (L.map (stR ρ)).map (Rp T) := by
    intro L hg hT'
    rw [Measure.map_map (measurable_Rp_apply T) (measurable_stR hρ.1.meas)]
    refine Measure.map_congr ?_
    filter_upwards [hg, hT'] with π hπ hπT
    show R π T = R (st (ρ π) π) T
    rw [R_st hπ, hπT, min_self]
  rw [hfin L1 hg1 hρT'.1, hfin L2 hg2 hρT'.2, hρ.2.2]
end final
end LevyJL
end
section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open MeasureTheory Filter
open scoped NNReal Topology ContDiff
namespace LevyJL
theorem main_thm (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (hreg : Measurable a ∧ Measurable b ∧ (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M))
    (hloc : ∀ (s₀ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)), ∃ δ : ℝ≥0, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        (Measurable a' ∧ Measurable b' ∧ (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν' z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)| ≤ M)) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), s₀ ≤ t → t ≤ s₀ + δ → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x)) ∧
        (∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun u => X u w) (Set.Ici t) t) ∧
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 l)) ∧
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P X) ∧
        ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
            letI : MeasurableSpace Ω₁ := m₁
            ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
              ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₁ X₁ →
                ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
                  letI : MeasurableSpace Ω₂ := m₂
                  ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                    ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                      EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                        (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₂ X₂ →
                      ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂  := by
  intro Ω₁ m₁ P₁ hP₁ X₁ hr₁ hl₁ hs₁ Ω₂ m₂ P₂ hP₂ X₂ hr₂ hl₂ hs₂ t
  have hreg' : Reg a b ν := hreg
  choose δf hδ rf hr a' b' ν' hwr hag hex hun using hloc
  let δ2 : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun z => δf z.1 z.2
  let r2 : ℝ≥0 × EuclideanSpace ℝ (Fin d) → ℝ := fun z => rf z.1 z.2
  have hwp : ∀ z : ℝ≥0 × EuclideanSpace ℝ (Fin d), WP (a' z.1 z.2) (b' z.1 z.2) (ν' z.1 z.2) :=
    fun z => ⟨hwr z.1 z.2, hex z.1 z.2, hun z.1 z.2⟩
  choose κa hκm hκs hκu using fun z => (hwp z).kap
  let W : Win a b ν :=
    { A := ancT δ2 r2
      X := ancX δ2 r2
      δ := fun k => δ2 (ancT δ2 r2 k, ancX δ2 r2 k)
      r := fun k => r2 (ancT δ2 r2 k, ancX δ2 r2 k)
      core := core δ2 r2
      κ := fun k => κa (ancT δ2 r2 k, ancX δ2 r2 k)
      core_meas := measurableSet_core δ2 r2
      cover := core_cover (fun z => hδ z.1 z.2) (fun z => hr z.1 z.2)
      spec := fun k z hz => core_spec δ2 r2 hz
      κm := fun k => hκm _
      loc := fun k => ⟨a' (ancT δ2 r2 k) (ancX δ2 r2 k), b' (ancT δ2 r2 k) (ancX δ2 r2 k),
        ν' (ancT δ2 r2 k) (ancX δ2 r2 k), hwr _ _, hag _ _, hκs (ancT δ2 r2 k, ancX δ2 r2 k),
        hκu (ancT δ2 r2 k, ancX δ2 r2 k)⟩ }
  obtain ⟨hX1m, hX1i, hX1mp⟩ := solves_iff.1 hs₁
  obtain ⟨hX2m, hX2i, hX2mp⟩ := solves_iff.1 hs₂
  have hrc1 : ∀ w, Rcll (fun t => X₁ t w) := fun w => ⟨hr₁ w, hl₁ w⟩
  have hrc2 : ∀ w, Rcll (fun t => X₂ t w) := fun w => ⟨hr₂ w, hl₂ w⟩
  have : IsProbabilityMeasure (P₁.map (sp X₁)) :=
    Measure.isProbabilityMeasure_map (measurable_sp hX1m).aemeasurable
  have : IsProbabilityMeasure (P₂.map (sp X₂)) :=
    Measure.isProbabilityMeasure_map (measurable_sp hX2m).aemeasurable
  have hinit : (P₁.map (sp X₁)).map (Rp 0) = (P₂.map (sp X₂)).map (Rp 0) := by
    rw [law_marg hrc1 hX1m 0, law_marg hrc2 hX2m 0, hX1i, hX2i]
  have := marg_eq W hreg' (law_good hrc1 hX1m) (law_good hrc2 hX2m)
    (fun f hf hfc => law_mpf hrc1 hX1m hf.continuous (hreg'.meas hf) (hX1mp f hf hfc))
    (fun f hf hfc => law_mpf hrc2 hX2m hf.continuous (hreg'.meas hf) (hX2mp f hf hfc)) hinit t
  rwa [law_marg hrc1 hX1m t, law_marg hrc2 hX2m t] at this
end LevyJL
end
open MeasureTheory Filter
open scoped NNReal Topology ContDiff
theorem solution (d : ℕ) [NeZero d]
    (a : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (b : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ν : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    (hreg : Measurable a ∧ Measurable b ∧ (∃ M : ℝ, ∀ z, ‖a z‖ ≤ M ∧ ‖b z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν z)| ≤ M))
    (hloc : ∀ (s₀ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin d)), ∃ δ : ℝ≥0, 0 < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∃ (a' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
        (b' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (ν' : ℝ≥0 × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))),
        (Measurable a' ∧ Measurable b' ∧ (∃ M : ℝ, ∀ z, ‖a' z‖ ≤ M ∧ ‖b' z‖ ≤ M) ∧
        (∀ z, Integrable (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2)) (ν' z)) ∧
        (∀ Γ : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet Γ →
          Measurable (fun z => ∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)) ∧
          ∃ M : ℝ, ∀ z, |∫ y in Γ, ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) ∂(ν' z)| ≤ M)) ∧
        (∀ (t : ℝ≥0) (x : EuclideanSpace ℝ (Fin d)), s₀ ≤ t → t ≤ s₀ + δ → ‖x - x₀‖ < r →
          a' (t, x) = a (t, x) ∧ b' (t, x) = b (t, x) ∧ ν' (t, x) = ν (t, x)) ∧
        (∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∃ (Ω : Type) (m : MeasurableSpace Ω),
            letI : MeasurableSpace Ω := m
            ∃ P : Measure Ω, IsProbabilityMeasure P ∧
              ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun u => X u w) (Set.Ici t) t) ∧
                (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun u => X u w) (𝓝[<] t) (𝓝 l)) ∧
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P X) ∧
        ∀ (s : ℝ≥0) (μ' : Measure (EuclideanSpace ℝ (Fin d))), IsProbabilityMeasure μ' →
          ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
            letI : MeasurableSpace Ω₁ := m₁
            ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
              ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
                EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                  (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₁ X₁ →
                ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
                  letI : MeasurableSpace Ω₂ := m₂
                  ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
                    ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                      EthierKurtz.SolvesLevyTypeMartingaleProblem (fun z => a' (z.1 + s, z.2))
                        (fun z => b' (z.1 + s, z.2)) (fun z => ν' (z.1 + s, z.2)) μ' P₂ X₂ →
                      ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    ∀ (Ω₁ : Type) (m₁ : MeasurableSpace Ω₁),
      letI : MeasurableSpace Ω₁ := m₁
      ∀ P₁ : Measure Ω₁, IsProbabilityMeasure P₁ →
        ∀ X₁ : ℝ≥0 → Ω₁ → EuclideanSpace ℝ (Fin d),
          (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₁ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₁ s w) (𝓝[<] t) (𝓝 l)) →
          EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₁ X₁ →
          ∀ (Ω₂ : Type) (m₂ : MeasurableSpace Ω₂),
            letI : MeasurableSpace Ω₂ := m₂
            ∀ P₂ : Measure Ω₂, IsProbabilityMeasure P₂ →
              ∀ X₂ : ℝ≥0 → Ω₂ → EuclideanSpace ℝ (Fin d),
                (∀ w (t : ℝ≥0), ContinuousWithinAt (fun s => X₂ s w) (Set.Ici t) t) →
          (∀ w (t : ℝ≥0), 0 < t → ∃ l, Tendsto (fun s => X₂ s w) (𝓝[<] t) (𝓝 l)) →
                EthierKurtz.SolvesLevyTypeMartingaleProblem a b ν μ P₂ X₂ →
                ∀ t : ℝ≥0, Measure.map (X₁ t) P₁ = Measure.map (X₂ t) P₂ :=
  LevyJL.main_thm d a b ν hreg hloc μ

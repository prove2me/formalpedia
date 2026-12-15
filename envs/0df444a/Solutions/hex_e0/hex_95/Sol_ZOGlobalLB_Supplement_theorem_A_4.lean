-- Prove2me | solution 1 for ZOGlobalLB.Supplement.theorem_A_4
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:12:45.814541+00:00
-- url     : https://prove2.me/submissions/7cc32cbf-0647-42fc-a6ad-240c83b40912

import Mathlib
import Definitions.hex_db.hex_c1.Def_ZOGlobalLB_Supplement_adaptiveScore

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal RealInnerProductSpace Topology

universe u
open ZOGlobalLB ZOGlobalLB.Supplement

lemma gauss_facts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P) :
    Integrable Z P ∧ ∫ ω, Z ω ∂P = 0 ∧ Integrable (fun ω => Z ω ^ 2) P ∧
      ∫ ω, Z ω ^ 2 ∂P = 1 := by
  have i1 : Integrable id (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 1
    exact this.integrable (by norm_num)
  have i2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) := by
    have := memLp_id_gaussianReal (μ := 0) (v := 1) 2
    have h2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := by exact_mod_cast this
    exact h2.integrable_sq
  have h1 : Integrable id (P.map Z) := by rw [hZ.map_eq]; exact i1
  have h2 : Integrable (fun x : ℝ => x ^ 2) (P.map Z) := by rw [hZ.map_eq]; exact i2
  have e1 : ∫ ω, Z ω ∂P = 0 := by
    have := hZ.integral_eq
    rw [integral_id_gaussianReal] at this
    exact this
  have e2 : ∫ ω, Z ω ^ 2 ∂P = 1 := by
    have h := hZ.integral_comp (f := fun x : ℝ => x ^ 2) i2.aestronglyMeasurable
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    have hv2 : Var[fun x : ℝ => x; gaussianReal 0 1] = ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) :=
      variance_of_integral_eq_zero aemeasurable_id (integral_id_gaussianReal (μ := 0) (v := 1))
    rw [hv2] at hv
    simp only [Function.comp_def] at h
    rw [h, hv]; simp
  exact ⟨(integrable_map_measure h1.aestronglyMeasurable hZ.aemeasurable).mp h1, e1,
    (integrable_map_measure h2.aestronglyMeasurable hZ.aemeasurable).mp h2, e2⟩

lemma indep_smul {Ω β F : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {H : Ω → β} (hZ : HasLaw Z (gaussianReal 0 1) P) (hZm : Measurable Z)
    (hH : Measurable H)
    (hind : IndepFun Z H P) (b : β → F) (hb : Measurable b)
    (hbi : Integrable (fun ω => b (H ω)) P) :
    Integrable (fun ω => Z ω • b (H ω)) P ∧ ∫ ω, Z ω • b (H ω) ∂P = 0 := by
  obtain ⟨iZ, eZ, -, -⟩ := gauss_facts hZ
  have hi : IndepFun Z (fun ω => b (H ω)) P := hind.comp measurable_id hb
  refine ⟨hi.integrable_smul iZ hbi, ?_⟩
  rw [hi.integral_fun_smul_eq_smul_integral iZ.aestronglyMeasurable hbi.aestronglyMeasurable,
    eZ, zero_smul]

lemma indep_sq {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Ω → ℝ} {H : Ω → β} (hZ : HasLaw Z (gaussianReal 0 1) P) (hZm : Measurable Z)
    (hH : Measurable H)
    (hind : IndepFun Z H P) (c : β → ℝ) (hc : Measurable c)
    (hci : Integrable (fun ω => c (H ω)) P) :
    Integrable (fun ω => Z ω ^ 2 * c (H ω)) P ∧
      ∫ ω, Z ω ^ 2 * c (H ω) ∂P = ∫ ω, c (H ω) ∂P := by
  obtain ⟨-, -, iZ, eZ⟩ := gauss_facts hZ
  have hi : IndepFun (fun ω => Z ω ^ 2) (fun ω => c (H ω)) P :=
    hind.comp (φ := fun x : ℝ => x ^ 2) (by fun_prop) hc
  refine ⟨hi.integrable_mul iZ hci, ?_⟩
  rw [hi.integral_fun_mul_eq_mul_integral iZ.aestronglyMeasurable hci.aestronglyMeasurable]
  simp [eZ]

lemma meas_grad {β : Type*} [MeasurableSpace β] {p : ℕ} (m : β → E p → ℝ) (v : E p)
    (hm : ∀ w, Measurable fun h => m h w) (hd : ∀ h, DifferentiableAt ℝ (m h) v) :
    Measurable (fun h => gradient (m h) v) := by
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  have hrepr : (fun h => gradient (m h) v) =
      fun h => ∑ c, ⟪b c, gradient (m h) v⟫ • b c := by
    funext h; exact (b.sum_repr' _).symm
  rw [hrepr]
  refine Finset.measurable_sum _ fun c _ => Measurable.smul_const ?_ _
  -- coordinate as a limit of difference quotients
  refine measurable_of_tendsto_metrizable
    (f := fun (k : ℕ) h => (((k : ℝ) + 1)⁻¹)⁻¹ •
      (m h (v + (0 + ((k : ℝ) + 1)⁻¹) • b c) - m h (v + (0 : ℝ) • b c))) ?_ ?_
  · intro k
    exact ((hm _).sub (hm _)).const_smul (((k : ℝ) + 1)⁻¹)⁻¹
  · rw [tendsto_pi_nhds]
    intro h
    have hg := (hd h).hasGradientAt.hasFDerivAt
    have hline : HasDerivAt (fun t : ℝ => v + t • b c) (b c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b c)).const_add v
    have hg' : HasFDerivAt (m h) (InnerProductSpace.toDual ℝ (E p) (gradient (m h) v))
        (v + (0 : ℝ) • b c) := by simpa using hg
    have hcomp := hg'.comp_hasDerivAt (0 : ℝ) hline
    have hval : (InnerProductSpace.toDual ℝ (E p) (gradient (m h) v)) (b c) =
        ⟪b c, gradient (m h) v⟫ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_comm]
    rw [hval] at hcomp
    have hs := hcomp.tendsto_slope_zero
    have hseq : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Filter.Eventually.of_forall fun k => ?_⟩
      · simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      · simp; positivity
    exact hs.comp hseq

/-- The normalized gradient direction `a_i(h) = ∇m_i(h)(v) / s_i(h)` on the Gaussian branch. -/
noncomputable def aG {n p : ℕ} (v : E p) (branch : (i : Fin n) → (Fin i.val → ℝ) → Bool)
    (variance : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (mean : (i : Fin n) → (Fin i.val → ℝ) → E p → ℝ) (i : Fin n) (h : Fin i.val → ℝ) : E p :=
  if branch i h then (Real.sqrt (variance i h))⁻¹ • gradient (mean i h) v else 0

/-- The conditional energy. -/
noncomputable def eG {n p : ℕ} (v : E p) (branch : (i : Fin n) → (Fin i.val → ℝ) → Bool)
    (variance : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (mean : (i : Fin n) → (Fin i.val → ℝ) → E p → ℝ) (i : Fin n) (h : Fin i.val → ℝ) : ℝ :=
  if branch i h then ‖gradient (mean i h) v‖ ^ 2 / variance i h else 0

theorem solution {n p : ℕ} (v : E p) {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (branch : (i : Fin n) → (Fin i.val → ℝ) → Bool)
    (variance : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (mean : (i : Fin n) → (Fin i.val → ℝ) → E p → ℝ)
    (deterministic : (i : Fin n) → (Fin i.val → ℝ) → ℝ)
    (Y : Ω → Fin n → ℝ) (Z : Fin n → Ω → ℝ)
    (hbranch : ∀ i, Measurable (branch i))
    (hvariance : ∀ i, Measurable (variance i))
    (hdet : ∀ i, Measurable (deterministic i))
    (hYmeas : ∀ i, Measurable fun ω => Y ω i)
    (hmeanMeas : ∀ i w, Measurable fun h => mean i h w)
    (hmean : ∀ i h, DifferentiableAt ℝ (mean i h) v)
    (hpos : ∀ i h, branch i h = true → 0 < variance i h)
    (hY : ∀ ω i, Y ω i =
      if branch i (transcriptPrefix Y i ω) then
        mean i (transcriptPrefix Y i ω) v +
          Real.sqrt (variance i (transcriptPrefix Y i ω)) * Z i ω
      else deterministic i (transcriptPrefix Y i ω))
    (hZmeas : ∀ i, Measurable (Z i))
    (hZlaw : ∀ i, HasLaw (Z i) (gaussianReal 0 1) P)
    (hZpast : ∀ i, IndepFun (Z i) (transcriptPrefix Y i) P)
    (henergy : (∑ i, ∫⁻ ω, ENNReal.ofReal
      (if branch i (transcriptPrefix Y i ω) then
        ‖gradient (mean i (transcriptPrefix Y i ω)) v‖ ^ 2 /
          variance i (transcriptPrefix Y i ω)
       else 0) ∂P) ≠ ⊤) :
    (∀ᵐ ω ∂P,
      gradient (fun w : E p => ∑ i,
        if branch i (transcriptPrefix Y i ω) then
          -(Y ω i - mean i (transcriptPrefix Y i ω) w) ^ 2 /
            (2 * variance i (transcriptPrefix Y i ω))
        else 0) v =
      ∑ i, adaptiveScore v branch variance mean Y i ω) ∧
    (∀ (i : Fin n) (φ : (Fin i.val → ℝ) → ℝ), Measurable φ →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ h, |φ h| ≤ M) →
      Integrable (fun ω => φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω ∂P) = 0 ∧
      Integrable (fun ω => φ (transcriptPrefix Y i ω) *
        ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) *
          ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P) =
        ∫ ω, φ (transcriptPrefix Y i ω) *
          (if branch i (transcriptPrefix Y i ω) then
            ‖gradient (mean i (transcriptPrefix Y i ω)) v‖ ^ 2 /
              variance i (transcriptPrefix Y i ω)
           else 0) ∂P) ∧
    (∀ i j : Fin n, i ≠ j →
      Integrable (fun ω =>
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω)) P ∧
      (∫ ω,
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) ∂P) = 0) ∧
    Integrable (fun ω => ‖∑ i, adaptiveScore v branch variance mean Y i ω‖ ^ 2) P ∧
    (∫ ω, ‖∑ i, adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P) =
      ∑ i, ∫ ω, ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P := by
  have hHm : ∀ i, Measurable (transcriptPrefix Y i) := fun i =>
    measurable_pi_iff.mpr fun k => hYmeas _
  have hgm : ∀ i, Measurable (fun h => gradient (mean i h) v) := fun i =>
    meas_grad (mean i) v (hmeanMeas i) (hmean i)
  have hbm : ∀ i, MeasurableSet {h | branch i h = true} := fun i =>
    hbranch i (measurableSet_singleton true)
  have ham : ∀ i, Measurable (aG v branch variance mean i) := fun i =>
    Measurable.ite (hbm i) (((hvariance i).sqrt.inv).smul (hgm i)) measurable_const
  have hem : ∀ i, Measurable (eG v branch variance mean i) := fun i =>
    Measurable.ite (hbm i) (((hgm i).norm.pow_const 2).div (hvariance i)) measurable_const
  have hae : ∀ i h, ‖aG v branch variance mean i h‖ ^ 2 = eG v branch variance mean i h := by
    intro i h
    unfold aG eG
    by_cases hb : branch i h = true
    · have hv := hpos i h hb
      rw [if_pos hb, if_pos hb, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt hv.le]
      field_simp
    · rw [if_neg hb, if_neg hb]; simp
  have henn : ∀ i h, 0 ≤ eG v branch variance mean i h := fun i h => by
    rw [← hae]; positivity
  have hS : ∀ i ω, adaptiveScore v branch variance mean Y i ω =
      Z i ω • aG v branch variance mean i (transcriptPrefix Y i ω) := by
    intro i ω
    unfold adaptiveScore aG
    by_cases hb : branch i (transcriptPrefix Y i ω) = true
    · have hv := hpos i _ hb
      have hs : Real.sqrt (variance i (transcriptPrefix Y i ω)) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
      have hsq := Real.mul_self_sqrt hv.le
      have hYi : Y ω i = mean i (transcriptPrefix Y i ω) v +
          Real.sqrt (variance i (transcriptPrefix Y i ω)) * Z i ω := by
        rw [hY ω i, if_pos hb]
      rw [if_pos hb, if_pos hb, smul_smul, hYi]
      congr 1
      rw [add_sub_cancel_left, div_eq_iff hv.ne']
      field_simp
      linear_combination (Z i ω) * hsq
    · rw [if_neg hb, if_neg hb, smul_zero]
  have hei : ∀ i, Integrable (fun ω => eG v branch variance mean i (transcriptPrefix Y i ω)) P := by
    intro i
    have hne : ∫⁻ ω, ENNReal.ofReal (eG v branch variance mean i (transcriptPrefix Y i ω)) ∂P ≠ ⊤ :=
      (ENNReal.sum_ne_top.mp henergy) i (Finset.mem_univ i)
    exact (lintegral_ofReal_ne_top_iff_integrable ((hem i).comp (hHm i)).aestronglyMeasurable
      (ae_of_all _ fun ω => henn i _)).mp hne
  have haL2 : ∀ i, MemLp (fun ω => aG v branch variance mean i (transcriptPrefix Y i ω)) 2 P :=
    fun i => (memLp_two_iff_integrable_sq_norm ((ham i).comp (hHm i)).aestronglyMeasurable).mpr
      (by have := hei i; simp only [← hae] at this; exact this)
  have hai : ∀ i, Integrable (fun ω => aG v branch variance mean i (transcriptPrefix Y i ω)) P :=
    fun i => (haL2 i).integrable (by norm_num)
  have hSm : ∀ i, AEStronglyMeasurable (fun ω => adaptiveScore v branch variance mean Y i ω) P :=
    fun i => (((hZmeas i).smul ((ham i).comp (hHm i))).aestronglyMeasurable).congr
      (ae_of_all _ fun ω => (hS i ω).symm)
  have hnsq : ∀ i ω, ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 =
      Z i ω ^ 2 * eG v branch variance mean i (transcriptPrefix Y i ω) := fun i ω => by
    rw [hS, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hae]
  have hdiag : ∀ i, Integrable (fun ω => ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2) P :=
    fun i => (integrable_congr (ae_of_all _ (hnsq i))).mpr
      (indep_sq (hZlaw i) (hZmeas i) (hHm i) (hZpast i) _ (hem i) (hei i)).1
  have hSL2 : ∀ i, MemLp (fun ω => adaptiveScore v branch variance mean Y i ω) 2 P :=
    fun i => (memLp_two_iff_integrable_sq_norm (hSm i)).mpr (hdiag i)
  -- Part 2
  have part2 : ∀ (i : Fin n) (φ : (Fin i.val → ℝ) → ℝ), Measurable φ →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ h, |φ h| ≤ M) →
      Integrable (fun ω => φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) •
        adaptiveScore v branch variance mean Y i ω ∂P) = 0 ∧
      Integrable (fun ω => φ (transcriptPrefix Y i ω) *
        ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2) P ∧
      (∫ ω, φ (transcriptPrefix Y i ω) *
          ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 ∂P) =
        ∫ ω, φ (transcriptPrefix Y i ω) *
          eG v branch variance mean i (transcriptPrefix Y i ω) ∂P := by
    rintro i φ hφ ⟨M, hM0, hM⟩
    have hb_int : Integrable (fun ω => φ (transcriptPrefix Y i ω) •
        aG v branch variance mean i (transcriptPrefix Y i ω)) P := by
      refine Integrable.mono' ((hai i).norm.const_mul M)
        ((hφ.smul (ham i)).comp (hHm i)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
    have hc_int : Integrable (fun ω => φ (transcriptPrefix Y i ω) *
        eG v branch variance mean i (transcriptPrefix Y i ω)) P := by
      refine Integrable.mono' ((hei i).const_mul M)
        ((hφ.mul (hem i)).comp (hHm i)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (henn i _)]
      exact mul_le_mul_of_nonneg_right (hM _) (henn i _)
    obtain ⟨I1, E1⟩ := indep_smul (hZlaw i) (hZmeas i) (hHm i) (hZpast i)
      (fun h => φ h • aG v branch variance mean i h) (hφ.smul (ham i)) hb_int
    obtain ⟨I2, E2⟩ := indep_sq (hZlaw i) (hZmeas i) (hHm i) (hZpast i)
      (fun h => φ h * eG v branch variance mean i h) (hφ.mul (hem i)) hc_int
    have r1 : ∀ ω, φ (transcriptPrefix Y i ω) • adaptiveScore v branch variance mean Y i ω =
        Z i ω • (φ (transcriptPrefix Y i ω) •
          aG v branch variance mean i (transcriptPrefix Y i ω)) := fun ω => by
      rw [hS, smul_comm]
    have r2 : ∀ ω, φ (transcriptPrefix Y i ω) *
        ‖adaptiveScore v branch variance mean Y i ω‖ ^ 2 =
        Z i ω ^ 2 * (φ (transcriptPrefix Y i ω) *
          eG v branch variance mean i (transcriptPrefix Y i ω)) := fun ω => by
      rw [hnsq]; ring
    exact ⟨(integrable_congr (ae_of_all _ r1)).mpr I1,
      (integral_congr_ae (ae_of_all _ r1)).trans E1,
      (integrable_congr (ae_of_all _ r2)).mpr I2,
      (integral_congr_ae (ae_of_all _ r2)).trans E2⟩
  -- Part 3, ordered case
  have part3lt : ∀ i j : Fin n, i < j →
      Integrable (fun ω =>
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω)) P ∧
      (∫ ω,
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) ∂P) = 0 := by
    intro i j hij
    let pre : (Fin j.val → ℝ) → (Fin i.val → ℝ) := fun h k => h ⟨k.val, k.2.trans hij⟩
    have hpre : Measurable pre := measurable_pi_iff.mpr fun k => measurable_pi_apply _
    let σ : (Fin j.val → ℝ) → E p := fun h =>
      if branch i (pre h) then
        ((h ⟨i.val, hij⟩ - mean i (pre h) v) / variance i (pre h)) • gradient (mean i (pre h)) v
      else 0
    have hσm : Measurable σ :=
      Measurable.ite (hpre (hbm i))
        ((((measurable_pi_apply _).sub ((hmeanMeas i v).comp hpre)).div
          ((hvariance i).comp hpre)).smul ((hgm i).comp hpre)) measurable_const
    have hσ : ∀ ω, adaptiveScore v branch variance mean Y i ω = σ (transcriptPrefix Y j ω) :=
      fun ω => rfl
    have hψm : Measurable (fun h => ⟪σ h, aG v branch variance mean j h⟫) := hσm.inner (ham j)
    have hψi : Integrable (fun ω => ⟪σ (transcriptPrefix Y j ω),
        aG v branch variance mean j (transcriptPrefix Y j ω)⟫) P := by
      refine Integrable.mono' ((hSL2 i).norm.integrable_mul (haL2 j).norm)
        (hψm.comp (hHm j)).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      rw [← hσ]
      exact norm_inner_le_norm _ _
    obtain ⟨I, Ee⟩ := indep_smul (hZlaw j) (hZmeas j) (hHm j) (hZpast j)
      (fun h => ⟪σ h, aG v branch variance mean j h⟫) hψm hψi
    have r : ∀ ω, inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) =
        Z j ω • ⟪σ (transcriptPrefix Y j ω),
          aG v branch variance mean j (transcriptPrefix Y j ω)⟫ := fun ω => by
      rw [← hσ ω, hS j ω, inner_smul_right, smul_eq_mul]
    exact ⟨(integrable_congr (ae_of_all _ r)).mpr I, (integral_congr_ae (ae_of_all _ r)).trans Ee⟩
  have part3 : ∀ i j : Fin n, i ≠ j →
      Integrable (fun ω =>
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω)) P ∧
      (∫ ω,
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) ∂P) = 0 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact part3lt i j h
    · have := part3lt j i h
      exact ⟨(integrable_congr (ae_of_all _ fun ω => real_inner_comm _ _)).mpr this.1,
        (integral_congr_ae (ae_of_all _ fun ω => real_inner_comm _ _)).trans this.2⟩
  have hij_int : ∀ i j : Fin n, Integrable (fun ω =>
        inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω)) P := by
    intro i j
    by_cases h : i = j
    · subst h
      simpa only [real_inner_self_eq_norm_sq] using hdiag i
    · exact (part3 i j h).1
  have hnorm : ∀ ω, ‖∑ i, adaptiveScore v branch variance mean Y i ω‖ ^ 2 =
      ∑ i, ∑ j, inner ℝ (adaptiveScore v branch variance mean Y i ω)
          (adaptiveScore v branch variance mean Y j ω) := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp_rw [inner_sum]
  refine ⟨?_, ?_, part3, ?_, ?_⟩
  · -- Part 1
    refine ae_of_all _ fun ω => ?_
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, map_sum]
    apply HasFDerivAt.fun_sum
    intro i _
    unfold adaptiveScore
    by_cases hb : branch i (transcriptPrefix Y i ω) = true
    · have hv := hpos i _ hb
      simp only [if_pos hb]
      have hm := (hmean i (transcriptPrefix Y i ω)).hasGradientAt.hasFDerivAt
      have h1 := (((hm.const_sub (Y ω i)).pow 2).neg).mul_const
        (2 * variance i (transcriptPrefix Y i ω))⁻¹
      have e : (InnerProductSpace.toDual ℝ (E p))
          (((Y ω i - mean i (transcriptPrefix Y i ω) v) / variance i (transcriptPrefix Y i ω)) •
            gradient (mean i (transcriptPrefix Y i ω)) v) =
          (2 * variance i (transcriptPrefix Y i ω))⁻¹ •
            -((2 • (Y ω i - mean i (transcriptPrefix Y i ω) v) ^ (2 - 1)) •
              -(InnerProductSpace.toDual ℝ (E p))
                (gradient (mean i (transcriptPrefix Y i ω)) v)) := by
        ext x
        simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left,
          _root_.smul_apply, _root_.neg_apply, smul_eq_mul,
          nsmul_eq_mul, conj_trivial]
        norm_num
        field_simp
      rw [e]
      exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by
        simp [div_eq_mul_inv])
    · simp only [if_neg hb]
      rw [map_zero]
      exact hasFDerivAt_const _ _
  · intro i φ hφ hM
    exact part2 i φ hφ hM
  · exact (integrable_congr (ae_of_all _ hnorm)).mpr
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij_int i j)
  · rw [integral_congr_ae (ae_of_all _ hnorm),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hij_int i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hij_int i j),
      Finset.sum_eq_single i (fun j _ hji => (part3 i j (Ne.symm hji)).2) (by simp)]
    simp only [real_inner_self_eq_norm_sq]

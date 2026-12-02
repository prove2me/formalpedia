-- Prove2me | solution 1 for DeGiorgi.weakGrad_ae_eq_zero_on_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:00:00.752794+00:00
-- url     : https://prove2.me/submissions/812ad3a3-4b6f-47d2-8db3-7d5000e4c367

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
import Theorems.hex_7b.hex_76.Thm_DeGiorgi_sobolev_chain_rule

section
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
private theorem exists_smooth_trunc (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ ε) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ ε / 2 → deriv Φ s = 1) ∧
      (∀ s, ε ≤ |s| → deriv Φ s = 0) := by
  set β : ContDiffBump (0 : ℝ) := ⟨ε / 2, ε, by linarith, by linarith⟩
  set Φ : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, β t
  have hβ_smooth : ContDiff ℝ (⊤ : ℕ∞) (β : ℝ → ℝ) := β.contDiff
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ := by
    rw [contDiff_infty_iff_deriv]; exact ⟨fun x =>
      (β.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt,
      (show deriv Φ = β from funext fun s => Continuous.deriv_integral _ β.continuous 0 s) ▸ hβ_smooth⟩
  have hderiv_eq : ∀ s, deriv Φ s = β s := fun s =>
    Continuous.deriv_integral _ β.continuous 0 s
  have hΦ_zero : Φ 0 = 0 := integral_same
  have hΦ_lip : LipschitzWith 1 Φ := by
    apply lipschitzWith_of_nnnorm_deriv_le (hΦ_smooth.differentiable (by norm_cast))
    intro x; simp only [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, Real.norm_eq_abs, hderiv_eq]
    exact abs_le.mpr ⟨by linarith [β.nonneg' x], β.le_one⟩
  have hΦ_abs_le : ∀ s, |Φ s| ≤ |s| := fun s => by
    have := hΦ_lip.dist_le_mul s 0; simp [dist_eq_norm, hΦ_zero, Real.norm_eq_abs] at this; linarith
  have hderiv_vanish : ∀ s, ε ≤ |s| → deriv Φ s = 0 := fun s hs => by
    rw [hderiv_eq]; exact β.zero_of_le_dist (by simp; exact hs)
  have hΦ_const_pos : ∀ s, ε ≤ s → Φ s = Φ ε := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hlt; · rfl
    exact constant_of_derivWithin_zero (hΦ_smooth.differentiable (by norm_cast)).differentiableOn
      (fun x ⟨hxl, _⟩ => by rw [DifferentiableAt.derivWithin _ (uniqueDiffOn_Icc hlt x ⟨hxl, by linarith⟩)]
                            · exact hderiv_vanish x (by rw [abs_of_nonneg (by linarith)]; exact hxl)
                            · exact (hΦ_smooth.differentiable (by norm_cast)) x)
      s (right_mem_Icc.mpr hs)
  have hΦ_const_neg : ∀ s, s ≤ -ε → Φ s = Φ (-ε) := by
    intro s hs; rcases eq_or_lt_of_le hs with rfl | hlt; · rfl
    have hdiff := (hΦ_smooth.differentiable (by simp : (↑(⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0))
    exact (constant_of_derivWithin_zero hdiff.differentiableOn
      (fun x hx => by
        rw [DifferentiableAt.derivWithin (hdiff x) (uniqueDiffOn_Icc hlt x ⟨hx.1, le_of_lt hx.2⟩)]
        exact hderiv_vanish x (by rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.2]))
      (-ε) (right_mem_Icc.mpr hs)).symm
  refine ⟨Φ, hΦ_smooth, hΦ_zero, fun s => ?_, fun s => ?_, fun s hs => ?_, hderiv_vanish⟩
  · by_cases h : |s| ≤ ε
    · exact le_trans (hΦ_abs_le s) h
    · push_neg at h; cases le_or_gt 0 s with
      | inl hs => rw [hΦ_const_pos s (by linarith [abs_of_nonneg hs])]; exact le_trans (hΦ_abs_le ε) (by rw [abs_of_pos hε])
      | inr hs => rw [hΦ_const_neg s (by linarith [abs_of_neg hs])]; exact le_trans (hΦ_abs_le (-ε)) (by rw [abs_neg, abs_of_pos hε])
  · rw [hderiv_eq, abs_le]; exact ⟨by linarith [β.nonneg' s], β.le_one⟩
  · rw [hderiv_eq]; exact β.one_of_mem_closedBall (by simp [mem_closedBall]; exact hs)
private theorem exists_smooth_trunc' (ε : ℝ) (hε : 0 < ε) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ ε) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ ε / 2 → deriv Φ s = 1) ∧
      (∀ s, ε ≤ |s| → deriv Φ s = 0) := by
  obtain ⟨Φ, hΦ_smooth, hΦ_zero, hΦ_bdd, hΦ'_bdd, hΦ'_one, hΦ'_vanish⟩ :=
    exists_smooth_trunc ε hε
  exact ⟨Φ, hΦ_smooth, hΦ_zero, hΦ_bdd, hΦ'_bdd, hΦ'_one, hΦ'_vanish⟩
private theorem weakGrad_integral_test_eq_zero
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : MemW1p 2 u Ω) (hu_meas : Measurable u)
    {G : E → E} (hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ Ω) :
    ∫ x, ψ x • (fun x => if u x = 0 then G x i else 0) x = 0 := by
  have hGi_li_restrict : LocallyIntegrable (fun x => G x i) (volume.restrict Ω) := by
    exact hGi_mem.locallyIntegrable (by norm_num)
  have hGi_li : LocallyIntegrableOn (fun x => G x i) Ω := by
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hGi_li_restrict
  have hΦ : ∀ n : ℕ, ∃ Φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ ∧ Φ 0 = 0 ∧
      (∀ s, |Φ s| ≤ 1 / ((n : ℝ) + 1)) ∧ (∀ s, |deriv Φ s| ≤ 1) ∧
      (∀ s, |s| ≤ 1 / ((n : ℝ) + 1) / 2 → deriv Φ s = 1) ∧
      (∀ s, 1 / ((n : ℝ) + 1) ≤ |s| → deriv Φ s = 0) :=
    fun n => exists_smooth_trunc' (1 / ((n : ℝ) + 1)) (by positivity)
  choose Φ hΦ_smooth hΦ_zero hΦ_bdd hΦ'_bdd hΦ'_one hΦ'_vanish using hΦ
  have hchain : ∀ n, HasWeakPartialDeriv' i (fun x => deriv (Φ n) (u x) * G x i)
      (fun x => Φ n (u x)) Ω :=
    fun n => DeGiorgi.sobolev_chain_rule hΩ (hG i) hu hGi_mem
      (Φ n) (hΦ_smooth n) (hΦ_zero n) ⟨1, hΦ'_bdd n⟩
  --   ∫_Ω Φ_n(u(x)) · ∂_iψ(x) = -∫_Ω (Φ_n'(u(x)) · G_i(x)) · ψ(x)
  have hIBP : ∀ n, ∫ x in Ω, Φ n (u x) * (fderiv ℝ ψ x) (EuclideanSpace.single i 1) =
      -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x) :=
    fun n => hchain n ψ hψ hψ_cs hψ_supp
  have hderiv_ptwise : ∀ x, Filter.Tendsto
      (fun n => deriv (Φ n) (u x))
      Filter.atTop (nhds (if u x = 0 then 1 else 0)) := by
    intro x
    by_cases hux : u x = 0
    · -- When u(x) = 0: Φ_n'(0) = 1 for all n
      simp only [hux, ite_true]
      apply tendsto_atTop_of_eventually_const (i₀ := 0)
      intro n _
      exact hΦ'_one n 0 (by rw [abs_zero]; positivity)
    · -- When u(x) ≠ 0: for large n, Φ_n'(u(x)) = 0
      simp only [hux, ite_false]
      have hux_pos : 0 < |u x| := abs_pos.mpr hux
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / |u x|)
      apply tendsto_atTop_of_eventually_const (i₀ := N)
      intro n hn
      apply hΦ'_vanish n (u x)
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_le_iff₀ hn_pos]
      have hN' : 1 / |u x| < ↑n + 1 := by
        calc 1 / |u x| < ↑N := hN
          _ ≤ ↑n := by exact_mod_cast hn
          _ ≤ ↑n + 1 := le_add_of_nonneg_right (by positivity)
      linarith [(div_lt_iff₀ hux_pos).mp hN']
  -- Pointwise convergence of the full integrand
  have hptwise : ∀ x, Filter.Tendsto
      (fun n => (deriv (Φ n) (u x) * G x i) * ψ x)
      Filter.atTop (nhds ((if u x = 0 then G x i else 0) * ψ x)) := by
    intro x
    have key : Filter.Tendsto (fun n => deriv (Φ n) (u x) * G x i)
        Filter.atTop (nhds ((if u x = 0 then 1 else 0) * G x i)) :=
      (hderiv_ptwise x).mul (tendsto_const_nhds (x := G x i))
    have key2 : Filter.Tendsto (fun n => deriv (Φ n) (u x) * G x i * ψ x)
        Filter.atTop (nhds ((if u x = 0 then 1 else 0) * G x i * ψ x)) :=
      key.mul (tendsto_const_nhds (x := ψ x))
    have htarget : (if u x = 0 then G x i else 0) * ψ x =
        (if u x = 0 then 1 else 0) * G x i * ψ x := by split_ifs <;> ring
    rw [htarget]
    exact key2
  have hLHS_tendsto : Filter.Tendsto
      (fun n => ∫ x in Ω, Φ n (u x) *
        (fderiv ℝ ψ x) (EuclideanSpace.single i 1))
      Filter.atTop (nhds 0) := by
    -- diψ has compact support ⊆ tsupport ψ
    set diψ : E → ℝ := fun x => (fderiv ℝ ψ x) (EuclideanSpace.single i 1)
    have hdiψ_cs : HasCompactSupport diψ :=
      hψ_cs.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hdiψ_tsup : tsupport diψ ⊆ tsupport ψ :=
      tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i 1)
    -- ∫_Ω = ∫_{tsupport ψ} since integrand vanishes outside tsupport diψ ⊆ tsupport ψ ⊆ Ω
    have hK_meas := hψ_cs.isCompact.measure_lt_top (μ := volume)
    -- Get uniform bound M for ‖diψ‖
    have hdiψ_cont : Continuous diψ :=
      (hψ.continuous_fderiv (by norm_cast)).clm_apply continuous_const
    obtain ⟨M, hM_nn, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖diψ x‖ ≤ M := by
      obtain ⟨C, hC⟩ := hdiψ_cont.norm.bddAbove_range_of_hasCompactSupport hdiψ_cs.norm
      exact ⟨max C 0, le_max_right _ _, fun x => (hC ⟨x, rfl⟩).trans (le_max_left _ _)⟩
    -- Rewrite ∫_Ω = ∫_{tsupport ψ}
    have heq : ∀ n, ∫ x in Ω, Φ n (u x) * diψ x =
        ∫ x in tsupport ψ, Φ n (u x) * diψ x := by
      intro n
      exact setIntegral_eq_of_subset_of_forall_diff_eq_zero hΩ.measurableSet hψ_supp
        (fun x ⟨_, hx_not⟩ => by simp [image_eq_zero_of_notMem_tsupport
          (show x ∉ tsupport diψ from fun h => hx_not (hdiψ_tsup h))])
    -- Bound: ‖∫ Φ_n(u) * diψ‖ ≤ (1/(n+1)) * M * μ(K)
    set C₀ := M * (volume (tsupport ψ)).toReal
    have hbound : ∀ n : ℕ, ‖∫ x in Ω, Φ n (u x) * diψ x‖ ≤
        1 / ((n : ℝ) + 1) * C₀ := by
      intro n; rw [heq]
      calc ‖∫ x in tsupport ψ, Φ n (u x) * diψ x‖
          ≤ 1 / ((n : ℝ) + 1) * M * (volume (tsupport ψ)).toReal := by
            apply norm_setIntegral_le_of_norm_le_const hK_meas
            intro x _; rw [norm_mul, Real.norm_eq_abs]
            exact mul_le_mul (hΦ_bdd n (u x)) (hM x) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    -- 1/(n+1) → 0
    have h1n : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (h1.inv_tendsto_atTop).congr (fun n => by simp [one_div])
    have h_tend := (h1n.mul_const C₀)
    rw [zero_mul] at h_tend
    exact squeeze_zero_norm hbound (h_tend.congr fun n => by simp [one_div])
  have hRHS_tendsto : Filter.Tendsto
      (fun n => ∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x)
      Filter.atTop (nhds (∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x)) := by
    -- Dominated convergence with bound |G_i · ψ| (since |Φ_n'(u)| ≤ 1)
    -- G_i * ψ is integrable on Ω (G_i locally integrable, ψ bounded with compact support ⊆ Ω)
    have hGψ_int : IntegrableOn (fun x => G x i * ψ x) Ω := by
      -- G_i integrable on tsupport ψ (compact ⊆ Ω, G_i locally integrable on Ω)
      have hGi_int_K : IntegrableOn (fun x => G x i) (tsupport ψ) :=
        hGi_li.integrableOn_compact_subset hψ_supp hψ_cs.isCompact
      -- ψ is bounded
      obtain ⟨Mψ, hMψ⟩ := hψ.continuous.norm.bddAbove_range_of_hasCompactSupport hψ_cs.norm
      -- G_i * ψ integrable on tsupport ψ (G_i integrable, ψ bounded)
      have : IntegrableOn (fun x => G x i * ψ x) (tsupport ψ) := by
        apply Integrable.mono' (hGi_int_K.norm.mul_const Mψ)
        · exact hGi_int_K.aestronglyMeasurable.mul
            hψ.continuous.measurable.aestronglyMeasurable.restrict
        · exact ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hMψ ⟨x, rfl⟩) (norm_nonneg _)
      -- Extend to Ω: outside tsupport ψ, ψ = 0 so G_i * ψ = 0
      exact this.of_ae_diff_eq_zero hΩ.measurableSet.nullMeasurableSet
        (ae_of_all _ fun x ⟨_, hx⟩ => by simp [image_eq_zero_of_notMem_tsupport hx])
    -- Apply dominated convergence
    show Filter.Tendsto (fun n => ∫ x, (deriv (Φ n) (u x) * G x i) * ψ x ∂volume.restrict Ω)
        Filter.atTop (nhds (∫ x, (if u x = 0 then G x i else 0) * ψ x ∂volume.restrict Ω))
    apply MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => ‖G x i * ψ x‖)
    -- (1) AEStronglyMeasurable for each n: Φ_n' continuous, u arbitrary, G_i AE-meas, ψ meas
    · intro n
      have h1 : AEStronglyMeasurable (fun x => deriv (Φ n) (u x) * G x i)
          (volume.restrict Ω) := by
        exact (((hΦ_smooth n).continuous_deriv (by norm_cast)).measurable.comp hu_meas).aestronglyMeasurable.restrict.mul
          hGi_li.aestronglyMeasurable
      exact h1.mul hψ.continuous.measurable.aestronglyMeasurable.restrict
    -- (2) Dominator integrable
    · exact hGψ_int.norm
    -- (3) Norm bound
    · intro n
      exact ae_of_all _ fun x => by
        calc
          ‖(deriv (Φ n) (u x) * G x i) * ψ x‖
              = |deriv (Φ n) (u x)| * ‖G x i‖ * ‖ψ x‖ := by
                  simp [norm_mul, Real.norm_eq_abs, mul_assoc]
          _ ≤ 1 * ‖G x i‖ * ‖ψ x‖ := by
                gcongr
                exact hΦ'_bdd n (u x)
          _ = ‖G x i * ψ x‖ := by
                simp [norm_mul]
    -- (4) Pointwise convergence
    · exact ae_of_all _ fun x => hptwise x
  have hlim : ∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x = 0 := by
    have hRHS_neg : Filter.Tendsto
        (fun n => -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x))
        Filter.atTop (nhds (-(∫ x in Ω, (if u x = 0 then G x i else 0) * ψ x))) :=
      hRHS_tendsto.neg
    have hseq : (fun n => -(∫ x in Ω, (deriv (Φ n) (u x) * G x i) * ψ x)) =
        (fun n => ∫ x in Ω, Φ n (u x) *
          (fderiv ℝ ψ x) (EuclideanSpace.single i 1)) :=
        funext fun n => (hIBP n).symm
    rw [hseq] at hRHS_neg
    have := tendsto_nhds_unique hRHS_neg hLHS_tendsto
    linarith
  -- Since tsupport ψ ⊆ Ω, the integrand vanishes outside Ω
  have hsupp_eq : (fun x => ψ x • (fun x => if u x = 0 then G x i else 0) x) =
      (fun x => (if u x = 0 then G x i else 0) * ψ x) := by
    ext x; simp [smul_eq_mul, mul_comm]
  rw [hsupp_eq, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω)]
  · exact hlim
  · intro x hx
    have : ψ x = 0 := by
      by_contra hne
      exact hx (hψ_supp (subset_tsupport ψ hne))
    simp [this]
private theorem weakGrad_locallyIntegrableOn
    {Ω : Set E} (_hΩ : IsOpen Ω) {u : E → ℝ} (_hu : MemW1p 2 u Ω)
    {G : E → E} (_hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (hu_meas : Measurable u) :
    LocallyIntegrableOn (fun x => if u x = 0 then G x i else 0) Ω := by
  let _ := (inferInstance : NeZero d)
  have hGi_li_restrict : LocallyIntegrable (fun x => G x i) (volume.restrict Ω) := by
    exact hGi_mem.locallyIntegrable (by norm_num)
  have hGi_li : LocallyIntegrableOn (fun x => G x i) Ω := by
    exact locallyIntegrableOn_of_locallyIntegrable_restrict hGi_li_restrict
  -- For each x ∈ Ω, get a neighborhood where G_i is integrable, then the indicator is too
  intro x hxΩ
  obtain ⟨t, ht_mem, ht_int⟩ := hGi_li x hxΩ
  refine ⟨t, ht_mem, ?_⟩
  -- The indicator function is integrable on t (dominated by G_i on t)
  have heq : (fun x => if u x = 0 then G x i else 0) =
      (u ⁻¹' {0}).indicator (fun x => G x i) := by
    ext x; simp [Set.indicator, Set.mem_preimage, Set.mem_singleton_iff]
  rw [heq]
  exact ht_int.indicator (hu_meas (measurableSet_singleton 0))
end DeGiorgi
end
end

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E} (hΩ : IsOpen Ω) {u : E → ℝ}
    (hu : MemW1p 2 u Ω)
    {G : E → E} (hG : ∀ i, HasWeakPartialDeriv' i (fun x => G x i) u Ω) (i : Fin d)
    (hGi_mem : MemLp (fun x => G x i) 2 (volume.restrict Ω))
    (hu_meas : Measurable u) :
    ∀ᵐ x ∂(volume.restrict Ω), u x = 0 → G x i = 0 := by
  -- Define h(x) = indicator({u=0}) * G_i(x). We show h = 0 a.e. on Ω.
  set h : E → ℝ := fun x => if u x = 0 then G x i else 0 with hh_def
  -- It suffices to show h = 0 a.e. on Ω
  suffices hgoal : ∀ᵐ x ∂volume, x ∈ Ω → h x = 0 by
    rw [ae_restrict_iff' hΩ.measurableSet]
    filter_upwards [hgoal] with x hx hxΩ hux
    have := hx hxΩ
    simp only [hh_def, hux, ite_true] at this
    exact this
  -- Apply the fundamental lemma
  apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
  -- Sub-goal 1: h is locally integrable on Ω
  · exact weakGrad_locallyIntegrableOn hΩ hu hG i hGi_mem hu_meas
  -- Sub-goal 2: ∫ ψ • h = 0 for all smooth compactly supported ψ with supp ⊆ Ω
  · intro ψ hψ hψ_cs hψ_supp
    exact weakGrad_integral_test_eq_zero hΩ hu hu_meas hG i hGi_mem ψ hψ hψ_cs hψ_supp
end DeGiorgi

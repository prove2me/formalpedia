-- Prove2me | solution 1 for Nemytskii.exists_contDiffOn_lp_superposition_affine
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-17T22:19:41.227682+00:00
-- url     : https://prove2.me/submissions/df86c116-a1fc-47a4-9b9c-7e024aacf604

import Mathlib
import Theorems.hex_85.hex_6b.Thm_Nemytskii_exists_contDiffOn_lp_superposition_sub_zero
import Theorems.hex_0e.hex_f7.Thm_Nemytskii_exists_contDiffOn_lp_superposition_clm

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal
open scoped ENNReal

/-!
# SUP f36a28cd: `Lᵖ` plumbing (domination, CLMs from a.e.-linear families)
-/


noncomputable section

namespace Nemytskii

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}

lemma ae_mem_of_measure_compl {Ω : Set α} (hμ : μ Ωᶜ = 0) : ∀ᵐ z ∂μ, z ∈ Ω := by
  rw [ae_iff]; exact hμ

lemma aestronglyMeasurable_of_continuousOn' [TopologicalSpace α] [OpensMeasurableSpace α]
    [SecondCountableTopology α] {β : Type*} [TopologicalSpace β]
    [TopologicalSpace.PseudoMetrizableSpace β] {Ω : Set α} (hΩ : IsOpen Ω) (hμ : μ Ωᶜ = 0)
    {f : α → β} (hf : ContinuousOn f Ω) : AEStronglyMeasurable f μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_measure_compl hμ)]
  exact hf.aestronglyMeasurable hΩ.measurableSet

lemma eLpNorm_const_mul_norm {G : Type*} [NormedAddCommGroup G] (g : α → G) {c : ℝ}
    (hc : 0 ≤ c) : eLpNorm (fun z => c * ‖g z‖) p μ = ENNReal.ofReal c * eLpNorm g p μ := by
  have : (fun z => c * ‖g z‖) = c • (fun z => ‖g z‖) := rfl
  rw [this, eLpNorm_const_smul, eLpNorm_norm, Real.enorm_eq_ofReal hc]

lemma eLpNorm_le_of_ae_le_three [Fact (1 ≤ p)] {F G₁ G₂ G₃ : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G₁] [NormedAddCommGroup G₂] [NormedAddCommGroup G₃] {f : α → F}
    {g₁ : α → G₁} {g₂ : α → G₂} {g₃ : α → G₃} (h₁ : AEStronglyMeasurable g₁ μ)
    (h₂ : AEStronglyMeasurable g₂ μ) (h₃ : AEStronglyMeasurable g₃ μ) {c₁ c₂ c₃ B₁ B₂ B₃ : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hg₁ : eLpNorm g₁ p μ ≤ ENNReal.ofReal B₁) (hg₂ : eLpNorm g₂ p μ ≤ ENNReal.ofReal B₂)
    (hg₃ : eLpNorm g₃ p μ ≤ ENNReal.ofReal B₃)
    (h : ∀ᵐ z ∂μ, ‖f z‖ ≤ c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) :
    eLpNorm f p μ ≤ ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
  have hp : 1 ≤ p := Fact.out
  have m₁ : AEStronglyMeasurable (fun z => c₁ * ‖g₁ z‖) μ := h₁.norm.const_mul c₁
  have m₂ : AEStronglyMeasurable (fun z => c₂ * ‖g₂ z‖) μ := h₂.norm.const_mul c₂
  have m₃ : AEStronglyMeasurable (fun z => c₃ * ‖g₃ z‖) μ := h₃.norm.const_mul c₃
  calc eLpNorm f p μ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖ + c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_mono_ae_real h
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖ + c₂ * ‖g₂ z‖) p μ + eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ :=
        eLpNorm_add_le (m₁.add m₂) m₃ hp
    _ ≤ eLpNorm (fun z => c₁ * ‖g₁ z‖) p μ + eLpNorm (fun z => c₂ * ‖g₂ z‖) p μ +
          eLpNorm (fun z => c₃ * ‖g₃ z‖) p μ := by
        gcongr; exact eLpNorm_add_le m₁ m₂ hp
    _ = ENNReal.ofReal c₁ * eLpNorm g₁ p μ + ENNReal.ofReal c₂ * eLpNorm g₂ p μ +
          ENNReal.ofReal c₃ * eLpNorm g₃ p μ := by
        rw [eLpNorm_const_mul_norm g₁ hc₁, eLpNorm_const_mul_norm g₂ hc₂,
          eLpNorm_const_mul_norm g₃ hc₃]
    _ ≤ ENNReal.ofReal c₁ * ENNReal.ofReal B₁ + ENNReal.ofReal c₂ * ENNReal.ofReal B₂ +
          ENNReal.ofReal c₃ * ENNReal.ofReal B₃ := by gcongr
    _ = ENNReal.ofReal (c₁ * B₁ + c₂ * B₂ + c₃ * B₃) := by
        rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_mul hc₂, ← ENNReal.ofReal_mul hc₃,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma Lp_norm_le_of_ae_eq [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ)
    {f : α → F} (hu : u =ᵐ[μ] f) {B : ℝ} (hB : 0 ≤ B) (hf : eLpNorm f p μ ≤ ENNReal.ofReal B) :
    ‖u‖ ≤ B := by
  rw [Lp.norm_def, eLpNorm_congr_ae hu]
  exact ENNReal.toReal_le_of_le_ofReal hB hf

lemma eLpNorm_le_ofReal_norm [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (u : Lp F p μ) :
    eLpNorm u p μ ≤ ENNReal.ofReal ‖u‖ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top u)]

lemma exists_clm_lp_of_ae_linear [Fact (1 ≤ p)] {X F : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : X → α → F)
    (hm : ∀ h, MemLp (φ h) p μ) (hadd : ∀ h h', φ (h + h') =ᵐ[μ] φ h + φ h')
    (hsmul : ∀ (c : ℝ) h, φ (c • h) =ᵐ[μ] c • φ h) (B : ℝ)
    (hB : ∀ h, eLpNorm (φ h) p μ ≤ ENNReal.ofReal (B * ‖h‖)) :
    ∃ L : X →L[ℝ] Lp F p μ, ∀ h, L h =ᵐ[μ] φ h := by
  let L₀ : X →ₗ[ℝ] Lp F p μ :=
    { toFun := fun h => (hm h).toLp
      map_add' := fun h h' => by
        rw [← MemLp.toLp_add]; exact MemLp.toLp_congr _ _ (hadd h h')
      map_smul' := fun c h => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; exact MemLp.toLp_congr _ _ (hsmul c h) }
  refine ⟨L₀.mkContinuous (max B 0) fun h => ?_, fun h => (hm h).coeFn_toLp⟩
  refine Lp_norm_le_of_ae_eq _ (hm h).coeFn_toLp (by positivity) ((hB h).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

open Classical in
/-- An `Lᵖ` class of `f` when `f ∈ Lᵖ`, else `0`. -/
def toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] (μ : Measure α) (f : α → F) :
    Lp F p μ :=
  if h : MemLp f p μ then h.toLp else 0

lemma coeFn_toLpOrZero [Fact (1 ≤ p)] {F : Type*} [NormedAddCommGroup F] {f : α → F}
    (hf : MemLp f p μ) : (toLpOrZero (p := p) μ f : α → F) =ᵐ[μ] f := by
  classical
  unfold toLpOrZero; rw [dif_pos hf]; exact hf.coeFn_toLp

lemma eventually_add_inv_smul_mem {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) (h : X) :
    ∀ᶠ n : ℕ in atTop, x + ((n : ℝ) + 1)⁻¹ • h ∈ U := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat :
      Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa [one_div] using this
  have : Tendsto (fun n : ℕ => x + ((n : ℝ) + 1)⁻¹ • h) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add (ht.smul_const h)
  exact this.eventually (hU.mem_nhds hx)

end Nemytskii

/-!
# SUP f36a28cd: glue over child A (`exists_contDiffOn_lp_superposition_sub_zero`) and
child B (`exists_contDiffOn_lp_superposition_clm`)
-/


noncomputable section

namespace Nemytskii

namespace SUPglue

lemma norm_iteratedFDeriv_comp_clm_right_le {W G F : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : W → F} {s : Set W} (hs : IsOpen s) (g : G →L[ℝ] W) (hg : ‖g‖ ≤ 1)
    {n : WithTop ℕ∞} (hf : ContDiffOn ℝ n f s) {x : G} (hx : g x ∈ s) {i : ℕ}
    (hi : (i : WithTop ℕ∞) ≤ n) :
    ‖iteratedFDeriv ℝ i (f ∘ g) x‖ ≤ ‖iteratedFDeriv ℝ i f (g x)‖ := by
  have hs' : IsOpen (g ⁻¹' s) := hs.preimage g.continuous
  rw [← iteratedFDerivWithin_of_isOpen i hs' (show x ∈ g ⁻¹' s from hx),
    g.iteratedFDerivWithin_comp_right hf hs.uniqueDiffOn hs'.uniqueDiffOn hx hi,
    ← iteratedFDerivWithin_of_isOpen i hs hx]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hg)

end SUPglue

open SUPglue in
theorem exists_contDiffOn_lp_superposition_affine_aux
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α) (hΩ : IsOpen Ω)
    (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (κ : Y →L[ℝ] Lp E' 4 μ)
    (F : Λ → α → E → E' → F') (p₀ : Λ) (r c K : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E × E' => F p w.1 w.2.1 w.2.2) (Ω ×ˢ (ball (0 : E) c ×ˢ univ)))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ univ)))
    (haff : ∀ p ∈ ball p₀ r, ∀ z ∈ Ω, ∀ a ∈ ball (0 : E) c, ∀ q q' : E',
      F p z a (q + q') = F p z a q + F p z a q' - F p z a 0)
    (hbd : ∀ k ≤ 3, ∀ z ∈ Ω, ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : E) c, ∀ q : E',
      ‖iteratedFDeriv ℝ k (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (p, a, q)‖ ≤
        K * (1 + ‖q‖)) :
    ∃ ε > 0, ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ,
        T w z = F w.1 z (ι w.2 z) (κ w.2 z) - F w.1 z 0 0 := by
  classical
  let f : α → Λ × E × E' → F' := fun z w => F w.1 z w.2.1 w.2.2
  have hV : IsOpen (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ (univ : Set E'))) :=
    isOpen_ball.prod (isOpen_ball.prod isOpen_univ)
  let ι₁ : Λ × E →L[ℝ] Λ × E × E' := (ContinuousLinearMap.fst ℝ Λ E).prod
    ((ContinuousLinearMap.inl ℝ E E').comp (ContinuousLinearMap.snd ℝ Λ E))
  have hι₁ : ∀ w : Λ × E, ι₁ w = (w.1, w.2, 0) := fun w => rfl
  have hι₁n : ‖ι₁‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_
    rw [hι₁, one_mul]
    simp [Prod.norm_def]
  have hι₁V : ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ι₁ w ∈ ball p₀ r ×ˢ (ball (0 : E) c ×ˢ (univ : Set E')) := fun w hw =>
    ⟨hw.1, hw.2, mem_univ _⟩
  let J : E' →L[ℝ] Λ × E × E' :=
    (ContinuousLinearMap.inr ℝ Λ (E × E')).comp (ContinuousLinearMap.inr ℝ E E')
  have hJ : ∀ q, J q = (0, 0, q) := fun q => rfl
  let Lc : (Λ × E × E' →L[ℝ] F') →L[ℝ] (E' →L[ℝ] F') :=
    (ContinuousLinearMap.compL ℝ E' (Λ × E × E') F').flip J
  have hLc : ∀ Φ q, Lc Φ q = Φ (0, 0, q) := fun Φ q => rfl
  have hJn : ‖J‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
    rw [hJ, one_mul]
    simp [Prod.norm_def]
  have hLcn : ‖Lc‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun Φ => ?_
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun q => ?_
    rw [hLc, ← hJ]
    exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((J.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg _) hJn)) (norm_nonneg _))
  let G₀ : Λ → α → E → F' := fun p z a => F p z a 0
  let Gℓ : Λ → α → E → (E' →L[ℝ] F') := fun p z a => Lc (fderiv ℝ (f z) (p, a, 0))
  -- the affine splitting
  have hid : ∀ p ∈ ball p₀ r, ∀ z ∈ Ω, ∀ a ∈ ball (0 : E) c, ∀ q : E',
      F p z a q = F p z a 0 + Gℓ p z a q := by
    intro p hp z hz a ha q
    let Q : E' →+ F' :=
      { toFun := fun q => F p z a q - F p z a 0
        map_zero' := sub_self _
        map_add' := fun q q' => by
          show F p z a (q + q') - F p z a 0 = (F p z a q - F p z a 0) + (F p z a q' - F p z a 0)
          rw [haff p hp z hz a ha q q']
          abel }
    have hQc : Continuous Q := by
      have h1 : Continuous fun q : E' => F p z a q :=
        (hsmooth z hz).continuousOn.comp_continuous
          (continuous_const.prodMk (continuous_const.prodMk continuous_id))
          (fun q => ⟨hp, ha, mem_univ _⟩)
      exact h1.sub continuous_const
    have hdiff : DifferentiableAt ℝ (f z) (p, a, 0) :=
      ((hsmooth z hz).differentiableOn (by norm_num) _ ⟨hp, ha, mem_univ _⟩).differentiableAt
        (hV.mem_nhds ⟨hp, ha, mem_univ _⟩)
    have hγ : HasDerivAt (fun t : ℝ => ((p, a, t • q) : Λ × E × E')) (0, 0, (1 : ℝ) • q) 0 :=
      (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const q))
    have h1 : HasDerivAt (fun t : ℝ => f z (p, a, t • q))
        (fderiv ℝ (f z) (p, a, 0) (0, 0, (1 : ℝ) • q)) 0 :=
      hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ (by simp)
    have h2 : HasDerivAt (fun t : ℝ => f z (p, a, t • q)) (Q q) 0 := by
      have e : (fun t : ℝ => f z (p, a, t • q)) = fun t => F p z a 0 + t • Q q := by
        funext t
        have := map_real_smul Q hQc t q
        simp only [f]
        rw [← this]
        simp [Q]
      rw [e]
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Q q)).const_add (F p z a 0)
    have := h2.unique h1
    rw [one_smul] at this
    have hQ : Q q = F p z a q - F p z a 0 := rfl
    rw [hLc, ← this, hQ]
    abel
  -- hypotheses of child A for `G₀`
  set ε := c / (|C| + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hεc : ∀ y ∈ ball (0 : Y) ε, ∀ z ∈ Ω, ‖ι y z‖ < c := by
    intro y hy z hz
    rw [mem_ball_zero_iff] at hy
    have h1 : ‖ι y z‖ ≤ |C| * ‖y‖ :=
      (hιs y z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
    have h2 : |C| * ‖y‖ ≤ |C| * ε := mul_le_mul_of_nonneg_left hy.le (abs_nonneg C)
    have h3 : |C| * ε < c := by
      rw [hεdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hcA : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => G₀ p w.1 w.2) (Ω ×ˢ ball (0 : E) c) := by
    intro p hp
    exact (hcont p hp).comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
      (fun w hw => ⟨hw.1, hw.2, mem_univ _⟩)
  have heA : ∀ z, (fun w : Λ × E => G₀ w.1 z w.2) = f z ∘ ι₁ := fun z => by
    funext w; rfl
  have hsA : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E => G₀ w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c) := by
    intro z hz
    rw [heA]
    exact (hsmooth z hz).comp ι₁.contDiff.contDiffOn hι₁V
  have hbA : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => G₀ w.1 z w.2) w‖ ≤ K := by
    intro k _ hk z hz w hw
    rw [heA]
    refine (norm_iteratedFDeriv_comp_clm_right_le hV ι₁ hι₁n (hsmooth z hz) (hι₁V w hw)
      (by exact_mod_cast hk)).trans ?_
    have := hbd k hk z hz w.1 hw.1 w.2 hw.2 0
    rw [norm_zero, add_zero, mul_one] at this
    exact this
  -- hypotheses of child B for `Gℓ`
  have hcB : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E => Gℓ p w.1 w.2) (Ω ×ˢ ball (0 : E) c) := by
    intro p hp
    rw [continuousOn_clm_apply]
    intro q
    have h1 : ContinuousOn (fun w : α × E => F p w.1 w.2 q - F p w.1 w.2 0)
        (Ω ×ˢ ball (0 : E) c) :=
      ((hcont p hp).comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk continuousOn_const))
        (fun w hw => ⟨hw.1, hw.2, mem_univ _⟩)).sub (hcA p hp)
    refine h1.congr fun w hw => ?_
    have := hid p hp w.1 hw.1 w.2 hw.2 q
    simp only
    rw [this]
    abel
  have heB : ∀ z, (fun w : Λ × E => Gℓ w.1 z w.2) = Lc ∘ (fderiv ℝ (f z) ∘ ι₁) := fun z => by
    funext w; rfl
  have hfd : ∀ z ∈ Ω, ContDiffOn ℝ 2 (fderiv ℝ (f z))
      (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ (univ : Set E'))) := fun z hz =>
    (hsmooth z hz).fderiv_of_isOpen hV (by norm_num)
  have hsB : ∀ z ∈ Ω,
      ContDiffOn ℝ 2 (fun w : Λ × E => Gℓ w.1 z w.2) (ball p₀ r ×ˢ ball (0 : E) c) := by
    intro z hz
    rw [heB]
    exact Lc.contDiff.comp_contDiffOn ((hfd z hz).comp ι₁.contDiff.contDiffOn hι₁V)
  have hbB : ∀ k : ℕ, k ≤ 2 → ∀ z ∈ Ω, ∀ w ∈ ball p₀ r ×ˢ ball (0 : E) c,
      ‖iteratedFDeriv ℝ k (fun w : Λ × E => Gℓ w.1 z w.2) w‖ ≤ K := by
    intro k hk z hz w hw
    rw [heB]
    have hO : IsOpen (ball p₀ r ×ˢ ball (0 : E) c) := isOpen_ball.prod isOpen_ball
    have hat : ContDiffAt ℝ 2 (fderiv ℝ (f z) ∘ ι₁) w :=
      ((hfd z hz).comp ι₁.contDiff.contDiffOn hι₁V).contDiffAt (hO.mem_nhds hw)
    refine (Lc.norm_iteratedFDeriv_comp_left hat (by exact_mod_cast hk)).trans ?_
    refine (mul_le_of_le_one_left (norm_nonneg _) hLcn).trans ?_
    refine (norm_iteratedFDeriv_comp_clm_right_le hV ι₁ hι₁n (hfd z hz) (hι₁V w hw)
      (by exact_mod_cast hk)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    have := hbd (k + 1) (by omega) z hz w.1 hw.1 w.2 hw.2 0
    rw [norm_zero, add_zero, mul_one] at this
    exact this
  obtain ⟨TA, hTA, hTAae⟩ := exists_contDiffOn_lp_superposition_sub_zero μ Ω hΩ hμ ι C hιc hιs
    hιL G₀ p₀ r c K ε hε hεc hcA hsA hbA
  obtain ⟨TB, hTB, hTBae⟩ := exists_contDiffOn_lp_superposition_clm μ Ω hΩ hμ ι C hιc hιs κ
    Gℓ p₀ r c K ε hε hεc hcB hsB hbB
  refine ⟨ε, hε, fun w => TA w + TB w, hTA.add hTB, fun w hw => ?_⟩
  filter_upwards [Lp.coeFn_add (TA w) (TB w), hTAae w hw, hTBae w hw,
    ae_mem_of_measure_compl hμ] with z h1 h2 h3 hz
  have ha : ι w.2 z ∈ ball (0 : E) c := by
    rw [mem_ball_zero_iff]; exact hεc w.2 hw.2 z hz
  rw [h1, Pi.add_apply, h2, h3, hid w.1 hw.1 z hz (ι w.2 z) ha ((κ w.2 : α → E') z)]
  simp only [G₀]
  abel

end Nemytskii

open Nemytskii

theorem solution
    {α : Type} [PseudoMetricSpace α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [Fact (1 ≤ (4 : ℝ≥0∞))] (μ : Measure α) (Ω : Set α) (hΩ : IsOpen Ω)
    (hμ : μ Ωᶜ = 0)
    {Λ Y E E' F' : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
    (ι : Y →ₗ[ℝ] (α → E)) (C : ℝ) (hιc : ∀ y, ContinuousOn (ι y) Ω)
    (hιs : ∀ y, ∀ z ∈ Ω, ‖ι y z‖ ≤ C * ‖y‖)
    (hιL : ∀ y, eLpNorm (ι y) 4 μ ≤ ENNReal.ofReal (C * ‖y‖))
    (κ : Y →L[ℝ] Lp E' 4 μ)
    (F : Λ → α → E → E' → F') (p₀ : Λ) (r c K : ℝ) (hr : 0 < r) (hc : 0 < c)
    (hcont : ∀ p ∈ ball p₀ r,
      ContinuousOn (fun w : α × E × E' => F p w.1 w.2.1 w.2.2) (Ω ×ˢ (ball (0 : E) c ×ˢ univ)))
    (hsmooth : ∀ z ∈ Ω,
      ContDiffOn ℝ 3 (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (ball p₀ r ×ˢ (ball (0 : E) c ×ˢ univ)))
    (haff : ∀ p ∈ ball p₀ r, ∀ z ∈ Ω, ∀ a ∈ ball (0 : E) c, ∀ q q' : E',
      F p z a (q + q') = F p z a q + F p z a q' - F p z a 0)
    (hbd : ∀ k ≤ 3, ∀ z ∈ Ω, ∀ p ∈ ball p₀ r, ∀ a ∈ ball (0 : E) c, ∀ q : E',
      ‖iteratedFDeriv ℝ k (fun w : Λ × E × E' => F w.1 z w.2.1 w.2.2) (p, a, q)‖ ≤
        K * (1 + ‖q‖)) :
    ∃ ε > 0, ∃ T : Λ × Y → Lp F' 4 μ, ContDiffOn ℝ 1 T (ball p₀ r ×ˢ ball (0 : Y) ε) ∧
      ∀ w ∈ ball p₀ r ×ˢ ball (0 : Y) ε, ∀ᵐ z ∂μ,
        T w z = F w.1 z (ι w.2 z) (κ w.2 z) - F w.1 z 0 0 :=
  Nemytskii.exists_contDiffOn_lp_superposition_affine_aux μ Ω hΩ hμ ι C hιc hιs hιL κ F p₀ r c K hr hc hcont hsmooth haff hbd

-- Prove2me | solution 1 for PersuasionStopping.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:19:27.987876+00:00
-- url     : https://prove2.me/submissions/99328eb5-fb6f-4b7b-9f1e-d082fe21623c

import Mathlib
import Definitions.hex_ab.hex_db.Def_PersuasionStopping_TimeRisk
import Theorems.hex_57.hex_ba.Thm_PersuasionStopping_solvesR_of_solvesD

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

/-- `x_≥(t) = ∫_{τ ≥ t} μ df`. -/
noncomputable def contBeliefGe (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : Θ → ℝ :=
  fun θ => ∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, p.1 θ ∂f

/-- `∫_{τ ≥ t} U(μ,τ) df`. -/
noncomputable def contValueGe (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  ∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, M.U p.1 p.2 ∂f

/-- Left limit of the slack: `G(t−) = ∫_{τ ≥ t} U − U(x_≥(t), t)`. -/
noncomputable def slackLeft (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  contValueGe M f t - M.Uhom (contBeliefGe f t) t

/-- Time shift `(μ, τ) ↦ (μ, τ + ε)`. -/
def shiftT (ε : ℝ) (p : (Θ → ℝ) × ℝ) : (Θ → ℝ) × ℝ := (p.1, p.2 + ε)

/-- The perturbation of `f`: on the set `A`, a fraction `a` of the mass is moved `ε` earlier and
a fraction `b` is moved `ε` later; the rest of `f` is unchanged. -/
noncomputable def perturb (f : Measure ((Θ → ℝ) × ℝ)) (A : Set ((Θ → ℝ) × ℝ)) (a b ε : ℝ) :
    Measure ((Θ → ℝ) × ℝ) :=
  f.restrict Aᶜ + ENNReal.ofReal (1 - a - b) • f.restrict A +
    ENNReal.ofReal a • (f.restrict A).map (shiftT (-ε)) +
    ENNReal.ofReal b • (f.restrict A).map (shiftT ε)

end PersuasionStopping.T3


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

lemma reg_eq_zero_of_sum {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ = 0) : x = 0 := by
  funext θ
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hx i)).1 hs θ (Finset.mem_univ _)

lemma reg_sum_pos {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ ≠ 0) : 0 < ∑ θ, x θ :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hx i) (Ne.symm hs)

lemma reg_normalize_mem {x : Θ → ℝ} (hx : ∀ θ, 0 ≤ x θ) (hs : ∑ θ, x θ ≠ 0) :
    (∑ θ, x θ)⁻¹ • x ∈ stdSimplex ℝ Θ := by
  have hp := reg_sum_pos hx hs
  refine ⟨fun θ => ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_nonneg (inv_nonneg.2 hp.le) (hx θ)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; exact inv_mul_cancel₀ hs

lemma reg_uhom_of_ne (M : Model Θ) {x : Θ → ℝ} (hs : ∑ θ, x θ ≠ 0) (t : ℝ) :
    M.Uhom x t = (∑ θ, x θ) * M.U ((∑ θ, x θ)⁻¹ • x) t := by
  simp [Uhom, hs]

lemma reg_uhom_zero (M : Model Θ) (t : ℝ) : M.Uhom 0 t = 0 := by simp [Uhom]

lemma reg_uhom_simplex (M : Model Θ) {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (t : ℝ) :
    M.Uhom μ t = M.U μ t := by
  rw [reg_uhom_of_ne M (by rw [hμ.2]; norm_num), hμ.2]; simp

lemma uhom_smul (M : Model Θ) (x : Θ → ℝ) (hx : ∀ θ, 0 ≤ x θ) (c : ℝ) (hc : 0 ≤ c) (t : ℝ) :
    M.Uhom (c • x) t = c * M.Uhom x t := by
  by_cases hs : ∑ θ, x θ = 0
  · have := reg_eq_zero_of_sum hx hs; subst this; simp [Uhom]
  rcases hc.eq_or_lt with h0 | hcp
  · subst h0; simp [Uhom]
  have hs' : ∑ θ, (c • x) θ = c * ∑ θ, x θ := by simp [Finset.mul_sum]
  have hne : ∑ θ, (c • x) θ ≠ 0 := by rw [hs']; exact mul_ne_zero hcp.ne' hs
  rw [reg_uhom_of_ne M hne, reg_uhom_of_ne M hs, hs']
  have : (c * ∑ θ, x θ)⁻¹ • (c • x) = (∑ θ, x θ)⁻¹ • x := by
    rw [smul_smul]; congr 1; field_simp
  rw [this]; ring

lemma uhom_convexOn (M : Model Θ) (hM : M.Standing) (t : ℝ) (ht : t ∈ M.T) :
    ConvexOn ℝ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} (fun x => M.Uhom x t) := by
  refine ⟨fun x hx y hy a b ha hb hab θ => ?_, ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx θ)) (mul_nonneg hb (hy θ))
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  have hx' : ∀ θ, 0 ≤ x θ := hx
  have hy' : ∀ θ, 0 ≤ y θ := hy
  by_cases hsx : ∑ θ, x θ = 0
  · have := reg_eq_zero_of_sum hx' hsx; subst this
    simp only [smul_zero, zero_add, reg_uhom_zero, mul_zero]
    rw [uhom_smul M y hy' b hb]
  by_cases hsy : ∑ θ, y θ = 0
  · have := reg_eq_zero_of_sum hy' hsy; subst this
    simp only [smul_zero, add_zero, reg_uhom_zero, mul_zero]
    rw [uhom_smul M x hx' a ha]
  set sx := ∑ θ, x θ
  set sy := ∑ θ, y θ
  have hpx : 0 < sx := reg_sum_pos hx' hsx
  have hpy : 0 < sy := reg_sum_pos hy' hsy
  have hssum : ∑ θ, (a • x + b • y) θ = a * sx + b * sy := by
    simp [Finset.sum_add_distrib, Finset.mul_sum, sx, sy]
  have hspos : 0 < a * sx + b * sy := by
    rcases ha.eq_or_lt with h | h
    · subst h; simp at hab; subst hab; simpa using hpy
    · exact add_pos_of_pos_of_nonneg (mul_pos h hpx) (mul_nonneg hb hpy.le)
  set s := a * sx + b * sy
  rw [reg_uhom_of_ne M (by rw [hssum]; exact hspos.ne'), hssum, reg_uhom_of_ne M hsx,
    reg_uhom_of_ne M hsy]
  -- convex combination in the simplex
  have hmx := reg_normalize_mem hx' hsx
  have hmy := reg_normalize_mem hy' hsy
  have hw1 : 0 ≤ a * sx / s := div_nonneg (mul_nonneg ha hpx.le) hspos.le
  have hw2 : 0 ≤ b * sy / s := div_nonneg (mul_nonneg hb hpy.le) hspos.le
  have hw : a * sx / s + b * sy / s = 1 := by rw [← add_div]; exact div_self hspos.ne'
  have hcomb : s⁻¹ • (a • x + b • y) = (a * sx / s) • (sx⁻¹ • x) + (b * sy / s) • (sy⁻¹ • y) := by
    funext θ; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
  have hconv := (hM.U_convex t ht).2 hmx hmy hw1 hw2 hw
  simp only [smul_eq_mul] at hconv
  rw [hcomb]
  calc s * M.U ((a * sx / s) • (sx⁻¹ • x) + (b * sy / s) • (sy⁻¹ • y)) t
      ≤ s * (a * sx / s * M.U (sx⁻¹ • x) t + b * sy / s * M.U (sy⁻¹ • y) t) :=
        mul_le_mul_of_nonneg_left hconv hspos.le
    _ = a * (sx * M.U (sx⁻¹ • x) t) + b * (sy * M.U (sy⁻¹ • y) t) := by
        field_simp

lemma uhom_bound (M : Model Θ) (hM : M.Standing) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Θ → ℝ, (∀ θ, 0 ≤ x θ) → ∀ t ∈ M.T, |M.Uhom x t| ≤ C * ∑ θ, x θ := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  refine ⟨max C 0, le_max_right _ _, fun x hx t ht => ?_⟩
  by_cases hs : ∑ θ, x θ = 0
  · rw [reg_eq_zero_of_sum hx hs]; simp [Uhom]
  rw [reg_uhom_of_ne M hs, abs_mul, abs_of_pos (reg_sum_pos hx hs), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (_, t) ⟨reg_normalize_mem hx hs, ht⟩).trans
    (le_max_left _ _)) (reg_sum_pos hx hs).le

lemma uhom_continuousOn (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2) :
    ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) ({x | ∀ θ, 0 ≤ x θ} ×ˢ M.T) := by
  set s : Set ((Θ → ℝ) × ℝ) := {x | ∀ θ, 0 ≤ x θ} ×ˢ M.T
  have hsum : Continuous (fun q : (Θ → ℝ) × ℝ => ∑ θ, q.1 θ) := by fun_prop
  intro q0 hq0
  by_cases h0 : ∑ θ, q0.1 θ = 0
  · -- at the origin: |Uhom| ≤ C Σx → 0
    have hx0 : q0.1 = 0 := reg_eq_zero_of_sum hq0.1 h0
    obtain ⟨C, hC0, hC⟩ := uhom_bound M hM
    have hval : M.Uhom q0.1 q0.2 = 0 := by rw [hx0]; exact reg_uhom_zero M _
    show Tendsto (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) (𝓝[s] q0) (𝓝 (M.Uhom q0.1 q0.2))
    rw [hval]
    have hT : Tendsto (fun q : (Θ → ℝ) × ℝ => C * ∑ θ, q.1 θ) (𝓝[s] q0) (𝓝 0) := by
      have : Tendsto (fun q : (Θ → ℝ) × ℝ => C * ∑ θ, q.1 θ) (𝓝 q0) (𝓝 (C * ∑ θ, q0.1 θ)) :=
        (continuous_const.mul hsum).tendsto q0
      rw [h0, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hT
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [Real.norm_eq_abs]; exact hC q.1 hq.1 q.2 hq.2
  · set s' := s ∩ {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0}
    have hmem : {q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≠ 0} ∈ 𝓝[s] q0 :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hsum continuous_const).mem_nhds h0)
    rw [← continuousWithinAt_inter' hmem]
    have hg : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => (∑ θ, q.1 θ) *
        M.U ((∑ θ, q.1 θ)⁻¹ • q.1) q.2) s' q0 := by
      refine (hsum.continuousWithinAt).mul ?_
      have hin : ContinuousWithinAt (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) s' q0 := by
        refine ContinuousWithinAt.prodMk ?_ continuousWithinAt_snd
        exact ((hsum.continuousWithinAt).inv₀ h0).smul continuousWithinAt_fst
      have hmap : MapsTo (fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) s' M.D :=
        fun q hq => ⟨reg_normalize_mem hq.1.1 hq.2, hq.1.2⟩
      have hU0 : ContinuousWithinAt (Function.uncurry M.U) M.D
          ((∑ θ, q0.1 θ)⁻¹ • q0.1, q0.2) := h2.1 _ (hmap ⟨hq0, h0⟩)
      have hU := ContinuousWithinAt.comp (g := Function.uncurry M.U)
        (f := fun q : (Θ → ℝ) × ℝ => ((∑ θ, q.1 θ)⁻¹ • q.1, q.2)) hU0 hin hmap
      exact hU
    refine hg.congr (fun q hq => reg_uhom_of_ne M hq.2 q.2) (reg_uhom_of_ne M h0 q0.2)

lemma uhom_unifCont (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2) :
    ∀ η > 0, ∃ δ > 0, ∀ x y : Θ → ℝ, (∀ θ, 0 ≤ x θ) → (∀ θ, 0 ≤ y θ) →
      ∑ θ, x θ ≤ 1 → ∑ θ, y θ ≤ 1 → (∀ θ, |x θ - y θ| < δ) →
      ∀ t ∈ M.T, |M.Uhom x t - M.Uhom y t| < η := by
  set K : Set ((Θ → ℝ) × ℝ) := {q | (∀ θ, 0 ≤ q.1 θ) ∧ ∑ θ, q.1 θ ≤ 1 ∧ q.2 ∈ M.T}
  have hKsub : K ⊆ (Icc (0 : Θ → ℝ) 1) ×ˢ Icc 0 M.Tbar := by
    intro q hq
    refine ⟨⟨fun θ => hq.1 θ, fun θ => ?_⟩, hq.2.2⟩
    have := Finset.single_le_sum (f := q.1) (fun i _ => hq.1 i) (Finset.mem_univ θ)
    exact this.trans hq.2.1
  have hKcl : IsClosed K := by
    have e : K = (⋂ θ, {q : (Θ → ℝ) × ℝ | 0 ≤ q.1 θ}) ∩
        ({q : (Θ → ℝ) × ℝ | ∑ θ, q.1 θ ≤ 1} ∩ (Prod.snd ⁻¹' M.T)) := by
      ext q; simp [K]
    rw [e]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · exact isClosed_iInter fun θ => isClosed_le continuous_const
        ((continuous_apply θ).comp continuous_fst)
    · exact isClosed_le (continuous_finsetSum _ fun θ _ =>
        (continuous_apply θ).comp continuous_fst) continuous_const
    · exact isClosed_Icc.preimage continuous_snd
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hKcl hKsub
  have hcont : ContinuousOn (fun q : (Θ → ℝ) × ℝ => M.Uhom q.1 q.2) K :=
    (uhom_continuousOn M hM h2).mono fun q hq => ⟨hq.1, hq.2.2⟩
  have hu := hK.uniformContinuousOn_of_continuous hcont
  rw [Metric.uniformContinuousOn_iff] at hu
  intro η hη
  obtain ⟨δ, hδ, hδ'⟩ := hu η hη
  refine ⟨δ, hδ, fun x y hx hy hsx hsy hxy t ht => ?_⟩
  have := hδ' (x, t) ⟨hx, hsx, ht⟩ (y, t) ⟨hy, hsy, ht⟩ (by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_pi_lt_iff hδ]
    intro θ; rw [Real.dist_eq]; exact hxy θ)
  rwa [Real.dist_eq] at this

section Integrals
variable (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ))

lemma reg_ae_D (hf : M.InDeltaMu0 f) : ∀ᵐ p ∂f, p ∈ M.D := by
  rw [ae_iff]; simpa [Set.compl_def] using hf.2.1

lemma reg_ae_simplex (hf : M.InDeltaMu0 f) : ∀ᵐ p ∂f, p.1 ∈ stdSimplex ℝ Θ := by
  filter_upwards [reg_ae_D M f hf] with p hp using hp.1

lemma reg_integrable_bdd (hf : M.InDeltaMu0 f) (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g)
    (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) : Integrable g f := by
  have := hf.1
  exact Integrable.of_bound hg.aestronglyMeasurable B (by simpa [Real.norm_eq_abs] using hB)

lemma reg_coord_bdd (hf : M.InDeltaMu0 f) (θ : Θ) : ∀ᵐ p ∂f, |p.1 θ| ≤ 1 := by
  filter_upwards [reg_ae_simplex M f hf] with p hp
  have := mem_Icc_of_mem_stdSimplex hp θ
  rw [abs_le]; constructor <;> linarith [this.1, this.2]

lemma reg_meas_coord (θ : Θ) : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
  (measurable_pi_apply θ).comp measurable_fst

lemma reg_integrable_coord (hf : M.InDeltaMu0 f) (θ : Θ) :
    Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) f :=
  reg_integrable_bdd M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ)

lemma reg_U_bdd (hM : M.Standing) (hf : M.InDeltaMu0 f) :
    ∃ C, ∀ᵐ p ∂f, |M.U p.1 p.2| ≤ C := by
  obtain ⟨C, hC⟩ := hM.U_bdd
  exact ⟨C, by filter_upwards [reg_ae_D M f hf] with p hp using hC p hp⟩

lemma reg_meas_U (hM : M.Standing) : Measurable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) :=
  hM.U_meas

/-- Nonnegativity and total mass of `∫_S μ df` for a measurable set `S`. -/
lemma reg_setBelief (hf : M.InDeltaMu0 f) (S : Set ((Θ → ℝ) × ℝ)) :
    (∀ θ, 0 ≤ ∫ p in S, p.1 θ ∂f) ∧ ∑ θ, (∫ p in S, p.1 θ ∂f) ≤ 1 := by
  have := hf.1
  have hs := reg_ae_simplex M f hf
  refine ⟨fun θ => integral_nonneg_of_ae (ae_restrict_of_ae (by
    filter_upwards [hs] with p hp using hp.1 θ)), ?_⟩
  rw [← integral_finsetSum _ (fun θ _ => (reg_integrable_coord M f hf θ).integrableOn)]
  have hsum1 : ∀ᵐ p ∂f, ∑ θ, p.1 θ = 1 := by filter_upwards [hs] with p hp using hp.2
  have hint : Integrable (fun p : (Θ → ℝ) × ℝ => ∑ θ, p.1 θ) f :=
    integrable_finsetSum _ fun θ _ => reg_integrable_coord M f hf θ
  have hnn : 0 ≤ᵐ[f] (fun p : (Θ → ℝ) × ℝ => ∑ θ, p.1 θ) := by
    filter_upwards [hs] with p hp
    exact Finset.sum_nonneg fun θ _ => hp.1 θ
  calc ∫ p in S, ∑ θ, p.1 θ ∂f ≤ ∫ p, ∑ θ, p.1 θ ∂f := setIntegral_le_integral hint hnn
    _ = ∫ p, (1 : ℝ) ∂f := integral_congr_ae hsum1
    _ = 1 := by simp

end Integrals

lemma contBelief_nonneg (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : (∀ θ, 0 ≤ contBelief f t θ) ∧ ∑ θ, contBelief f t θ ≤ 1 :=
  reg_setBelief M f hf _

lemma contBeliefGe_nonneg (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : (∀ θ, 0 ≤ contBeliefGe f t θ) ∧ ∑ θ, contBeliefGe f t θ ≤ 1 :=
  reg_setBelief M f hf _

/-- Right limit of `∫_{τ > s} g`. -/
lemma reg_tendsto_right (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) (t : ℝ) :
    Tendsto (fun s => ∫ p in {p : (Θ → ℝ) × ℝ | s < p.2}, g p ∂f) (𝓝[Ici t] t)
      (𝓝 (∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, g p ∂f)) := by
  have := hf.1
  have hm : ∀ s : ℝ, MeasurableSet {p : (Θ → ℝ) × ℝ | s < p.2} :=
    fun s => measurableSet_lt measurable_const measurable_snd
  simp_rw [← integral_indicator (hm _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const B) ?_
  · exact Eventually.of_forall fun s => (hg.indicator (hm s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [hB] with p hp
    rw [Real.norm_eq_abs]
    by_cases h : s < p.2 <;> simp [Set.indicator, h, hp, (abs_nonneg _).trans hp]
  · refine Eventually.of_forall fun p => ?_
    by_cases h : t < p.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h)] with s hs
      simp [Set.indicator, h, show s < p.2 from hs]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : ¬ s < p.2 := fun h' => h (lt_of_le_of_lt hs h')
      simp [Set.indicator, h, this]

/-- Left limit of `∫_{τ > s} g`, which is `∫_{τ ≥ t} g`. -/
lemma reg_tendsto_left (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (g : (Θ → ℝ) × ℝ → ℝ) (hg : Measurable g) (B : ℝ) (hB : ∀ᵐ p ∂f, |g p| ≤ B) (t : ℝ) :
    Tendsto (fun s => ∫ p in {p : (Θ → ℝ) × ℝ | s < p.2}, g p ∂f) (𝓝[<] t)
      (𝓝 (∫ p in {p : (Θ → ℝ) × ℝ | t ≤ p.2}, g p ∂f)) := by
  have := hf.1
  have hm : ∀ s : ℝ, MeasurableSet {p : (Θ → ℝ) × ℝ | s < p.2} :=
    fun s => measurableSet_lt measurable_const measurable_snd
  have hm' : MeasurableSet {p : (Θ → ℝ) × ℝ | t ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  simp_rw [← integral_indicator (hm _), ← integral_indicator hm']
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_
    (integrable_const B) ?_
  · exact Eventually.of_forall fun s => (hg.indicator (hm s)).aestronglyMeasurable
  · refine Eventually.of_forall fun s => ?_
    filter_upwards [hB] with p hp
    rw [Real.norm_eq_abs]
    by_cases h : s < p.2 <;> simp [Set.indicator, h, hp, (abs_nonneg _).trans hp]
  · refine Eventually.of_forall fun p => ?_
    by_cases h : t ≤ p.2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have : s < p.2 := lt_of_lt_of_le hs h
      simp [Set.indicator, h, this]
    · push Not at h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
      have : ¬ s < p.2 := not_lt.2 (le_of_lt hs)
      have h' : ¬ t ≤ p.2 := not_le.2 h
      simp [Set.indicator, h', this]

lemma contBelief_rightCont (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : ContinuousWithinAt (contBelief f) (Ici t) t := by
  rw [ContinuousWithinAt, tendsto_pi_nhds]
  intro θ
  exact reg_tendsto_right M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ) t

lemma contBelief_leftLim (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    (t : ℝ) : Tendsto (contBelief f) (𝓝[<] t) (𝓝 (contBeliefGe f t)) := by
  rw [tendsto_pi_nhds]
  intro θ
  exact reg_tendsto_left M f hf _ (reg_meas_coord θ) 1 (reg_coord_bdd M f hf θ) t

lemma slack_rightCont (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.Tint) :
    ContinuousWithinAt (M.slack f) (Ici t) t := by
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hV : Tendsto (M.contValue f) (𝓝[Ici t] t) (𝓝 (M.contValue f t)) :=
    reg_tendsto_right M f hf _ (reg_meas_U M hM) C hC t
  have hx : Tendsto (fun s => (contBelief f s, s)) (𝓝[Ici t] t)
      (𝓝[{x | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (contBelief f t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(contBelief_rightCont M f hf t).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
      with s hs hs'
    exact ⟨(contBelief_nonneg M f hf s).1, ⟨ht.1.trans hs, le_of_lt hs'⟩⟩
  have hU := ((uhom_continuousOn M hM h2) (contBelief f t, t) ⟨(contBelief_nonneg M f hf t).1,
    ⟨ht.1, ht.2.le⟩⟩).tendsto.comp hx
  exact hV.sub hU

lemma slack_leftLim (M : Model Θ) (hM : M.Standing) (h2 : M.Assumption2)
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ Ioc 0 M.Tbar) :
    Tendsto (M.slack f) (𝓝[<] t) (𝓝 (slackLeft M f t)) := by
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hV : Tendsto (M.contValue f) (𝓝[<] t) (𝓝 (contValueGe M f t)) :=
    reg_tendsto_left M f hf _ (reg_meas_U M hM) C hC t
  have hx : Tendsto (fun s => (contBelief f s, s)) (𝓝[<] t)
      (𝓝[{x | ∀ θ, 0 ≤ x θ} ×ˢ M.T] (contBeliefGe f t, t)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(contBelief_leftLim M f hf t).prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds), ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)]
      with s hs hs'
    exact ⟨(contBelief_nonneg M f hf s).1, ⟨le_of_lt hs', (le_of_lt hs).trans ht.2⟩⟩
  have hU := ((uhom_continuousOn M hM h2) (contBeliefGe f t, t) ⟨(contBeliefGe_nonneg M f hf t).1,
    ⟨ht.1.le, ht.2⟩⟩).tendsto.comp hx
  exact hV.sub hU

/-- If no mass stops in `(a, b)`, the slack is nondecreasing on `[a, b)`. -/
lemma slack_mono_of_null (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (a b : ℝ) (hnull : f {p | p.2 ∈ Ioo a b} = 0) (t t' : ℝ)
    (hat : a ≤ t) (htt' : t ≤ t') (ht'b : t' < b) (ht : t ∈ M.T) (ht' : t' ∈ M.T) :
    M.slack f t ≤ M.slack f t' := by
  have hae : {p : (Θ → ℝ) × ℝ | t < p.2} =ᵐ[f] {p : (Θ → ℝ) × ℝ | t' < p.2} := by
    rw [ae_eq_set]
    constructor
    · refine measure_mono_null (fun p hp => ?_) hnull
      simp only [mem_diff, mem_setOf_eq, not_lt] at hp
      exact ⟨lt_of_le_of_lt hat hp.1, lt_of_le_of_lt hp.2 ht'b⟩
    · have : {p : (Θ → ℝ) × ℝ | t' < p.2} \ {p | t < p.2} = ∅ := by
        ext p; simp only [mem_diff, mem_setOf_eq, not_lt, mem_empty_iff_false, iff_false,
          not_and, not_le]; intro h; exact lt_of_le_of_lt htt' h
      rw [this, measure_empty]
  have hB : contBelief f t = contBelief f t' := by
    funext θ; exact setIntegral_congr_set hae
  have hV : M.contValue f t = M.contValue f t' := setIntegral_congr_set hae
  unfold slack
  rw [hB, hV]
  have hx := (contBelief_nonneg M f hf t').1
  suffices M.Uhom (contBelief f t') t' ≤ M.Uhom (contBelief f t') t by linarith
  by_cases hs : ∑ θ, contBelief f t' θ = 0
  · simp [Uhom, hs]
  rw [reg_uhom_of_ne M hs, reg_uhom_of_ne M hs]
  exact mul_le_mul_of_nonneg_left (hM.U_antitone _ (reg_normalize_mem hx hs) ht ht' htt')
    (reg_sum_pos hx hs).le

lemma reg_D_closed (M : Model Θ) : IsClosed M.D :=
  (isClosed_stdSimplex ℝ Θ).prod isClosed_Icc

lemma reg_support_mem_D (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.InDeltaMu0 f)
    {p : (Θ → ℝ) × ℝ} (hp : InSupport f p) : p ∈ M.D := by
  by_contra h
  have := hp _ ((reg_D_closed M).isOpen_compl.mem_nhds h)
  rw [hf.2.1] at this; exact lt_irrefl _ this

lemma reg_inSupport_iff (f : Measure ((Θ → ℝ) × ℝ)) (p : (Θ → ℝ) × ℝ) :
    InSupport f p ↔ p ∈ f.support := (Measure.mem_support_iff_forall p).symm

/-- Nothing continues after `t̄`, so `G(t̄) = 0`; and `t̄ ∈ T`. -/
lemma supTime_props (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) :
    Model.supTime f ∈ M.T ∧ f {p | Model.supTime f < p.2} = 0 ∧
      M.slack f (Model.supTime f) = 0 := by
  have := hf.1
  set S := {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}
  have hST : S ⊆ M.T := by
    rintro t ⟨μ, hμ⟩; exact (reg_support_mem_D M f hf hμ).2
  have hne : S.Nonempty := by
    by_contra hS
    rw [Set.not_nonempty_iff_eq_empty] at hS
    have hsupp : f.support = ∅ := by
      ext p; simp only [mem_empty_iff_false, iff_false]
      intro hp
      have : p.2 ∈ S := ⟨p.1, (reg_inSupport_iff f _).2 hp⟩
      rw [hS] at this; exact this
    have h0 := Measure.measure_compl_support (μ := f)
    rw [hsupp, compl_empty, measure_univ] at h0
    exact one_ne_zero h0
  have hbdd : BddAbove S := ⟨M.Tbar, fun t ht => (hST ht).2⟩
  have hmem : Model.supTime f ∈ M.T := by
    obtain ⟨s0, hs0⟩ := hne
    exact ⟨(hST hs0).1.trans (le_csSup hbdd hs0), csSup_le ⟨s0, hs0⟩ fun t ht => (hST ht).2⟩
  have hnull : f {p | Model.supTime f < p.2} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (Measure.measure_compl_support (μ := f))
    intro hsup
    have : p.2 ∈ S := ⟨p.1, (reg_inSupport_iff f _).2 hsup⟩
    exact absurd (le_csSup hbdd this) (not_le.2 hp)
  refine ⟨hmem, hnull, ?_⟩
  have hr : f.restrict {p : (Θ → ℝ) × ℝ | Model.supTime f < p.2} = 0 :=
    Measure.restrict_eq_zero.2 hnull
  have hB : contBelief f (Model.supTime f) = 0 := by
    funext θ; simp [contBelief, hr]
  simp [slack, contValue, hr, hB, Uhom]

lemma null_of_gt_supTime (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) : f {p | p.2 < 0} = 0 ∧ f {p | M.Tbar < p.2} = 0 := by
  constructor
  · refine measure_mono_null (t := M.Dᶜ) (fun p hp => ?_) hf.2.1
    intro hD; exact absurd hD.2.1 (not_le.2 hp)
  · refine measure_mono_null (t := M.Dᶜ) (fun p hp => ?_) hf.2.1
    intro hD; exact absurd hD.2.2 (not_le.2 hp)

lemma reg_uhom_subadd (M : Model Θ) (hM : M.Standing) (t : ℝ) (ht : t ∈ M.T) (x y : Θ → ℝ)
    (hx : ∀ θ, 0 ≤ x θ) (hy : ∀ θ, 0 ≤ y θ) : M.Uhom (x + y) t ≤ M.Uhom x t + M.Uhom y t := by
  have hc := (uhom_convexOn M hM t ht).2 (show x ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} from hx)
    (show y ∈ {x : Θ → ℝ | ∀ θ, 0 ≤ x θ} from hy) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have hmid : ∀ θ, 0 ≤ ((1/2 : ℝ) • x + (1/2 : ℝ) • y) θ := fun θ => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx θ, hy θ]
  have e : x + y = (2 : ℝ) • ((1/2 : ℝ) • x + (1/2 : ℝ) • y) := by
    funext θ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [e, uhom_smul M _ hmid 2 (by norm_num)]
  linarith

/-- Jensen's inequality on the simplex for a bounded measurable convex function, without any
continuity assumption: shrink towards the mean into a compact piece of the face of the mean,
where a bounded convex function is Lipschitz. -/
lemma reg_jensen {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν] [NeZero ν]
    (F : α → Θ → ℝ) (hF : ∀ᵐ a ∂ν, F a ∈ stdSimplex ℝ Θ) (hFm : Measurable F)
    (g : (Θ → ℝ) → ℝ) (hg : ConvexOn ℝ (stdSimplex ℝ Θ) g) (C : ℝ)
    (hC : ∀ μ ∈ stdSimplex ℝ Θ, |g μ| ≤ C) (hgm : Measurable g) :
    g (⨍ a, F a ∂ν) ≤ ⨍ a, g (F a) ∂ν := by
  have hFb : ∀ᵐ a ∂ν, ‖F a‖ ≤ 1 := by
    filter_upwards [hF] with a ha
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun θ => ?_
    have := mem_Icc_of_mem_stdSimplex ha θ
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [this.1, this.2]
  have hFi : Integrable F ν := Integrable.of_bound hFm.aestronglyMeasurable 1 hFb
  have hFiθ : ∀ θ, Integrable (fun a => F a θ) ν := fun θ => hFi.eval θ
  set n := ⨍ a, F a ∂ν with hn
  have hnS : n ∈ stdSimplex ℝ Θ :=
    Convex.average_mem (convex_stdSimplex ℝ Θ) (isClosed_stdSimplex ℝ Θ) hF hFi
  have hm0 : 0 < ν.real univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hnθ : ∀ θ, n θ = (ν.real univ)⁻¹ * ∫ a, F a θ ∂ν := by
    intro θ; rw [hn, average_eq, Pi.smul_apply, eval_integral hFiθ, smul_eq_mul]
  -- the face of `n`
  have hface : ∀ θ, n θ = 0 → ∀ᵐ a ∂ν, F a θ = 0 := by
    intro θ h0
    have hint : ∫ a, F a θ ∂ν = 0 := by
      rw [hnθ] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact absurd h (inv_ne_zero hm0.ne')
      · exact h
    have hnn : 0 ≤ᵐ[ν] fun a => F a θ := by filter_upwards [hF] with a ha using ha.1 θ
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (hFiθ θ)).1 hint
  have hface' : ∀ᵐ a ∂ν, ∀ θ, n θ = 0 → F a θ = 0 := by
    rw [ae_all_iff]; intro θ
    by_cases h0 : n θ = 0
    · filter_upwards [hface θ h0] with a ha _ using ha
    · exact Eventually.of_forall fun a h => absurd h h0
  -- δ0
  set S := Finset.univ.filter (fun θ => 0 < n θ)
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    have : ∀ θ, n θ = 0 := fun θ => by
      have h1 := hnS.1 θ
      by_contra h2
      have : θ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_ne h1 (Ne.symm h2)⟩
      rw [hS] at this; simp at this
    have h2 := hnS.2
    rw [Finset.sum_eq_zero (fun θ _ => this θ)] at h2; norm_num at h2
  set δ0 := S.inf' hSne (fun θ => n θ / 2)
  have hδ0 : 0 < δ0 := by
    rw [Finset.lt_inf'_iff]; intro θ hθ
    exact half_pos (Finset.mem_filter.1 hθ).2
  have hδ0le : ∀ θ, 0 < n θ → δ0 ≤ n θ / 2 := fun θ hθ =>
    Finset.inf'_le (fun θ => n θ / 2) (Finset.mem_filter.2 ⟨Finset.mem_univ θ, hθ⟩)
  set K := {μ : Θ → ℝ | μ ∈ stdSimplex ℝ Θ ∧ ∀ θ, n θ / 2 ≤ μ θ ∧ (n θ = 0 → μ θ = 0)}
  have hKS : K ⊆ stdSimplex ℝ Θ := fun μ hμ => hμ.1
  have hKconv : Convex ℝ K := by
    intro μ hμ ν' hν a b ha hb hab
    refine ⟨convex_stdSimplex ℝ Θ hμ.1 hν.1 ha hb hab, fun θ => ⟨?_, fun h => ?_⟩⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := (hμ.2 θ).1; have h2 := (hν.2 θ).1
      have e : a * (n θ / 2) + b * (n θ / 2) = n θ / 2 := by rw [← add_mul, hab, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]
    · simp [(hμ.2 θ).2 h, (hν.2 θ).2 h]
  have hKcl : IsClosed K := by
    have e : K = stdSimplex ℝ Θ ∩ ⋂ θ, ({μ : Θ → ℝ | n θ / 2 ≤ μ θ} ∩
        {μ : Θ → ℝ | n θ = 0 → μ θ = 0}) := by
      ext μ; simp [K]
    rw [e]
    refine (isClosed_stdSimplex ℝ Θ).inter (isClosed_iInter fun θ => ?_)
    refine (isClosed_le continuous_const (continuous_apply θ)).inter ?_
    by_cases h : n θ = 0
    · simp only [h, true_implies]; exact isClosed_eq (continuous_apply θ) continuous_const
    · simp only [h, false_implies, setOf_true]; exact isClosed_univ
  -- Lipschitz bound on `K`
  have hlip : ∀ a ∈ K, ∀ b ∈ K, g b - g a ≤ (2 * C / δ0) * dist a b := by
    intro a ha b hb
    set d := dist a b
    rcases (dist_nonneg : 0 ≤ d).eq_or_lt with hd | hd
    · have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha.1)
      have : a = b := dist_eq_zero.1 hd.symm
      subst this; rw [sub_self]
      exact mul_nonneg (div_nonneg (by linarith) hδ0.le) dist_nonneg
    set s := δ0 / d
    have hs : 0 < s := div_pos hδ0 hd
    set z := b + s • (b - a)
    have hcoord : ∀ θ, |b θ - a θ| ≤ d := fun θ => by
      rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist a b θ
    have hz : z ∈ stdSimplex ℝ Θ := by
      refine ⟨fun θ => ?_, ?_⟩
      · simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        by_cases h0 : n θ = 0
        · rw [(ha.2 θ).2 h0, (hb.2 θ).2 h0]; simp
        · have hpos : 0 < n θ := lt_of_le_of_ne (hnS.1 θ) (Ne.symm h0)
          have h1 : δ0 ≤ b θ := (hδ0le θ hpos).trans (hb.2 θ).1
          have h2 := neg_abs_le (b θ - a θ)
          have h3 := hcoord θ
          have : s * d = δ0 := div_mul_cancel₀ δ0 hd.ne'
          nlinarith
      · simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
          Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, ha.1.2, hb.1.2]
        ring
    have hcomb : b = (1 / (1 + s)) • z + (s / (1 + s)) • a := by
      funext θ; simp only [z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp; ring
    have hconv := hg.2 hz ha.1 (by positivity : (0:ℝ) ≤ 1 / (1 + s))
      (by positivity : (0:ℝ) ≤ s / (1 + s)) (by field_simp)
    rw [← hcomb] at hconv
    simp only [smul_eq_mul] at hconv
    have hgz := abs_le.1 (hC z hz)
    have hga := abs_le.1 (hC a ha.1)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC a ha.1)
    have key : g b - g a ≤ 1 / (1 + s) * (2 * C) := by
      have : g b - g a ≤ 1 / (1 + s) * (g z - g a) := by
        have e : s / (1 + s) = 1 - 1 / (1 + s) := by field_simp; ring
        rw [e] at hconv; nlinarith
      exact this.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    calc g b - g a ≤ 1 / (1 + s) * (2 * C) := key
      _ ≤ 1 / s * (2 * C) := mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hs (by linarith)) (by positivity)
      _ = 2 * C / δ0 * d := by simp only [s]; field_simp
  have hcontK : ContinuousOn g K := by
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC n hnS)
    intro b hb
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (2 * C / δ0 + 1), by positivity, fun a ha had => ?_⟩
    have hL : 0 ≤ 2 * C / δ0 := by positivity
    rw [Real.dist_eq, abs_lt]
    have h1 := hlip a ha b hb
    have h2 := hlip b hb a ha
    rw [dist_comm] at h2
    have hd : dist a b * (2 * C / δ0 + 1) < ε := by
      rwa [lt_div_iff₀ (by positivity)] at had
    have hd0 := dist_nonneg (x := a) (y := b)
    constructor <;> nlinarith
  -- shrink map
  set φ : α → Θ → ℝ := fun a => (1/2 : ℝ) • F a + (1/2 : ℝ) • n
  have hφK : ∀ᵐ a ∂ν, φ a ∈ K := by
    filter_upwards [hF, hface'] with a ha hfa
    refine ⟨convex_stdSimplex ℝ Θ ha hnS (by norm_num) (by norm_num) (by norm_num),
      fun θ => ⟨?_, fun h => ?_⟩⟩
    · simp only [φ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [ha.1 θ]
    · simp [φ, h, hfa θ h]
  have hφm : Measurable φ := by simp only [φ]; fun_prop
  have hφi : Integrable φ ν := by
    show Integrable (fun a => (1/2 : ℝ) • F a + (1/2 : ℝ) • n) ν
    exact (hFi.smul (1/2 : ℝ)).add (integrable_const _)
  have hgφi : Integrable (g ∘ φ) ν := by
    refine Integrable.of_bound (hgm.comp hφm).aestronglyMeasurable C ?_
    filter_upwards [hφK] with a ha
    rw [Real.norm_eq_abs]; exact hC _ (hKS ha)
  have hgFi : Integrable (fun a => g (F a)) ν := by
    refine Integrable.of_bound (hgm.comp hFm).aestronglyMeasurable C ?_
    filter_upwards [hF] with a ha
    rw [Real.norm_eq_abs]; exact hC _ ha
  have hJ := hg.subset hKS hKconv |>.map_average_le hcontK hKcl hφK hφi hgφi
  have havφ : ⨍ a, φ a ∂ν = n := by
    have hn' : n = (ν.real univ)⁻¹ • ∫ a, F a ∂ν := by rw [hn, average_eq]
    show ⨍ a, ((1/2 : ℝ) • F a + (1/2 : ℝ) • n) ∂ν = n
    have hi1 : Integrable (fun a => (1/2 : ℝ) • F a) ν := hFi.smul (1/2 : ℝ)
    rw [average_eq, integral_add hi1 (integrable_const _), integral_smul, integral_const]
    funext θ
    have hθ := congrFun hn' θ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hθ ⊢
    rw [hθ]; field_simp; ring
  rw [havφ] at hJ
  have hle : ∀ᵐ a ∂ν, g (φ a) ≤ (1/2) * g (F a) + (1/2) * g n := by
    filter_upwards [hF] with a ha
    have := hg.2 ha hnS (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    simpa [φ, smul_eq_mul] using this
  have hmono : ⨍ a, g (φ a) ∂ν ≤ ⨍ a, ((1/2) * g (F a) + (1/2) * g n) ∂ν := by
    rw [average_eq, average_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_ae hgφi
      ((hgFi.const_mul _).add (integrable_const _)) hle) (inv_nonneg.2 hm0.le)
  have hsplit : ⨍ a, ((1/2) * g (F a) + (1/2) * g n) ∂ν =
      (1/2) * ⨍ a, g (F a) ∂ν + (1/2) * g n := by
    rw [average_eq, average_eq, integral_add (hgFi.const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have : g n ≤ (1/2) * ⨍ a, g (F a) ∂ν + (1/2) * g n := by
    have := hJ.trans hmono; rwa [hsplit] at this
  linarith

/-- Jensen for the homogeneous extension: `U(∫_E μ df, t) ≤ ∫_E U(μ, t) df`. -/
lemma reg_uhom_setIntegral_le (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.T) (E : Set ((Θ → ℝ) × ℝ)) :
    M.Uhom (fun θ => ∫ p in E, p.1 θ ∂f) t ≤ ∫ p in E, M.U p.1 t ∂f := by
  have := hf.1
  set ν := f.restrict E
  by_cases h0 : ν = 0
  · have hz : (fun θ => ∫ p in E, p.1 θ ∂f) = 0 := by
      funext θ; show ∫ p, p.1 θ ∂ν = 0; rw [h0]; simp
    have hz' : ∫ p in E, M.U p.1 t ∂f = 0 := by
      show ∫ p, M.U p.1 t ∂ν = 0; rw [h0]; simp
    rw [hz, hz', reg_uhom_zero]
  have : NeZero ν := ⟨h0⟩
  obtain ⟨C, hC⟩ := hM.U_bdd
  have hF : ∀ᵐ p ∂ν, p.1 ∈ stdSimplex ℝ Θ := ae_restrict_of_ae (reg_ae_simplex M f hf)
  have hgm : Measurable (fun μ : Θ → ℝ => M.U μ t) :=
    hM.U_meas.comp (measurable_id.prodMk measurable_const)
  have hJ := reg_jensen ν (fun p : (Θ → ℝ) × ℝ => p.1) hF measurable_fst
    (fun μ => M.U μ t) (hM.U_convex t ht) C (fun μ hμ => hC (μ, t) ⟨hμ, ht⟩) hgm
  have hm0 : 0 < ν.real univ := by
    rw [measureReal_def]; exact ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hcoord : ∀ θ, Integrable (fun p : (Θ → ℝ) × ℝ => p.1 θ) ν := fun θ =>
    (reg_integrable_coord M f hf θ).integrableOn
  have hFi : Integrable (fun p : (Θ → ℝ) × ℝ => p.1) ν := Integrable.of_eval hcoord
  have havS : ⨍ p, p.1 ∂ν ∈ stdSimplex ℝ Θ :=
    Convex.average_mem (convex_stdSimplex ℝ Θ) (isClosed_stdSimplex ℝ Θ) hF hFi
  have hx : (fun θ => ∫ p in E, p.1 θ ∂f) = ν.real univ • ⨍ p, p.1 ∂ν := by
    funext θ
    rw [average_eq, smul_smul, mul_inv_cancel₀ hm0.ne', one_smul, eval_integral hcoord]
  have hint : ∫ p in E, M.U p.1 t ∂f = ν.real univ * ⨍ p, M.U p.1 t ∂ν := by
    rw [average_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0.ne', one_mul]
  rw [hx, uhom_smul M _ havS.1 _ hm0.le, reg_uhom_simplex M havS, hint]
  exact mul_le_mul_of_nonneg_left hJ hm0.le

/-- `G(t) ≤ G(t−)`: stopping can only decrease the slack. -/
lemma slack_le_slackLeft (M : Model Θ) (hM : M.Standing) (f : Measure ((Θ → ℝ) × ℝ))
    (hf : M.InDeltaMu0 f) (t : ℝ) (ht : t ∈ M.T) : M.slack f t ≤ slackLeft M f t := by
  set E := {p : (Θ → ℝ) × ℝ | p.2 = t}
  have hE : MeasurableSet E := measurableSet_eq_fun measurable_snd measurable_const
  have hgt : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have hunion : {p : (Θ → ℝ) × ℝ | t ≤ p.2} = {p | t < p.2} ∪ E := by
    ext p; simp only [mem_setOf_eq, mem_union, E]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.ge
  have hdisj : Disjoint {p : (Θ → ℝ) × ℝ | t < p.2} E := by
    rw [Set.disjoint_left]; intro p hp hpE
    simp only [mem_setOf_eq, E] at hp hpE; rw [hpE] at hp; exact lt_irrefl _ hp
  obtain ⟨C, hC⟩ := reg_U_bdd M f hM hf
  have hUi : Integrable (fun p : (Θ → ℝ) × ℝ => M.U p.1 p.2) f :=
    reg_integrable_bdd M f hf _ (reg_meas_U M hM) C hC
  set xe : Θ → ℝ := fun θ => ∫ p in E, p.1 θ ∂f
  have hB : contBeliefGe f t = contBelief f t + xe := by
    funext θ
    simp only [contBeliefGe, contBelief, Pi.add_apply, xe]
    rw [hunion, setIntegral_union hdisj hE (reg_integrable_coord M f hf θ).integrableOn
      (reg_integrable_coord M f hf θ).integrableOn]
  have hV : contValueGe M f t = M.contValue f t + ∫ p in E, M.U p.1 t ∂f := by
    simp only [contValueGe, contValue]
    rw [hunion, setIntegral_union hdisj hE hUi.integrableOn hUi.integrableOn]
    congr 1
    refine setIntegral_congr_fun hE fun p hp => ?_
    simp only [mem_setOf_eq, E] at hp; rw [hp]
  have hxe : ∀ θ, 0 ≤ xe θ := (reg_setBelief M f hf E).1
  have hsub := reg_uhom_subadd M hM t ht (contBelief f t) xe (contBelief_nonneg M f hf t).1 hxe
  have hJ := reg_uhom_setIntegral_le M hM f hf t ht E
  unfold slackLeft slack
  rw [hB, hV]
  linarith

end PersuasionStopping.T3

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model
variable {Θ : Type} [Fintype Θ]

section PERT
variable (M : Model Θ) (f : Measure ((Θ → ℝ) × ℝ)) (A : Set ((Θ → ℝ) × ℝ)) (a b ε : ℝ)

/-- Standing hypotheses of the perturbation: `A` measurable, the times of `A` lie in
`[ε, Tbar − ε]` up to the `D`-membership of `f`, weights admissible. -/
structure PertOK : Prop where
  hf : M.InDeltaMu0 f
  hA : MeasurableSet A
  hAD : A ⊆ M.D
  hε : 0 ≤ ε
  hAT : ∀ p ∈ A, ε ≤ p.2 ∧ p.2 + ε ≤ M.Tbar
  ha : 0 ≤ a
  hb : 0 ≤ b
  hab : a + b ≤ 1

lemma pert_measurable_shiftT (c : ℝ) : Measurable (shiftT (Θ := Θ) c) :=
  measurable_fst.prodMk (measurable_snd.add_const c)

lemma pert_measurableSet_D : MeasurableSet M.D :=
  (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc

variable {M f A a b ε}

lemma pert_shift_mem (h : PertOK M f A a b ε) {p : (Θ → ℝ) × ℝ} (hp : p ∈ A) :
    shiftT (-ε) p ∈ M.D ∧ shiftT ε p ∈ M.D := by
  have hD := h.hAD hp
  have hT := h.hAT p hp
  refine ⟨⟨hD.1, ?_, ?_⟩, ⟨hD.1, ?_, ?_⟩⟩ <;> simp only [shiftT] <;>
    linarith [hD.2.1, hD.2.2, h.hε]

lemma pert_integrable (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) : Integrable g f := by
  obtain ⟨C, hC⟩ := hgb
  haveI := h.hf.1
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  have h0 : ∀ᵐ p ∂f, p ∈ M.D := by
    rw [ae_iff]; simpa [Set.compl_def] using h.hf.2.1
  filter_upwards [h0] with p hp
  simpa [Real.norm_eq_abs] using hC p hp

lemma pert_integrable_shift (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) (c : ℝ) (hc : c = ε ∨ c = -ε) :
    Integrable (g ∘ shiftT c) (f.restrict A) := by
  obtain ⟨C, hC⟩ := hgb
  haveI := h.hf.1
  refine Integrable.of_bound (hg.comp (pert_measurable_shiftT c)).aestronglyMeasurable C ?_
  refine ae_restrict_of_forall_mem h.hA fun p hp => ?_
  have := pert_shift_mem h hp
  rcases hc with rfl | rfl
  · simpa [Real.norm_eq_abs] using hC _ this.2
  · simpa [Real.norm_eq_abs] using hC _ this.1

variable (M f A a b ε)

lemma integral_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (g : (Θ → ℝ) × ℝ → ℝ)
    (hg : Measurable g) (hgb : ∃ C, ∀ p ∈ M.D, |g p| ≤ C) :
    ∫ p, g p ∂(perturb f A a b ε) = ∫ p, g p ∂f +
      ∫ p in A, (a * g (shiftT (-ε) p) + b * g (shiftT ε p) - (a + b) * g p) ∂f := by
  have hI := pert_integrable h g hg hgb
  have hIA : Integrable g (f.restrict A) := hI.restrict
  have hIAc : Integrable g (f.restrict Aᶜ) := hI.restrict
  have hIm : Integrable (g ∘ shiftT (-ε)) (f.restrict A) :=
    pert_integrable_shift h g hg hgb (-ε) (Or.inr rfl)
  have hIp : Integrable (g ∘ shiftT ε) (f.restrict A) :=
    pert_integrable_shift h g hg hgb ε (Or.inl rfl)
  have hMm : Integrable g ((f.restrict A).map (shiftT (-ε))) :=
    (integrable_map_measure hg.aestronglyMeasurable
      (pert_measurable_shiftT (-ε)).aemeasurable).2 hIm
  have hMp : Integrable g ((f.restrict A).map (shiftT ε)) :=
    (integrable_map_measure hg.aestronglyMeasurable
      (pert_measurable_shiftT ε).aemeasurable).2 hIp
  have hab1 : 0 ≤ 1 - a - b := by linarith [h.hab]
  unfold perturb
  rw [integral_add_measure (((hIAc.add_measure (hIA.smul_measure ENNReal.ofReal_ne_top))).add_measure
      (hMm.smul_measure ENNReal.ofReal_ne_top)) (hMp.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hIAc.add_measure (hIA.smul_measure ENNReal.ofReal_ne_top))
      (hMm.smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure hIAc (hIA.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_map (pert_measurable_shiftT (-ε)).aemeasurable hg.aestronglyMeasurable,
    integral_map (pert_measurable_shiftT ε).aemeasurable hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hab1, ENNReal.toReal_ofReal h.ha, ENNReal.toReal_ofReal h.hb,
    ← integral_add_compl h.hA hI]
  have hR : ∫ p in A, (a * g (shiftT (-ε) p) + b * g (shiftT ε p) - (a + b) * g p) ∂f =
      a * ∫ p in A, g (shiftT (-ε) p) ∂f + b * ∫ p in A, g (shiftT ε p) ∂f -
        (a + b) * ∫ p in A, g p ∂f := by
    rw [integral_sub, integral_add, integral_const_mul, integral_const_mul, integral_const_mul]
    · exact hIm.const_mul a
    · exact hIp.const_mul b
    · exact (hIm.const_mul a).add (hIp.const_mul b)
    · exact hIA.const_mul (a + b)
  rw [hR]
  simp only [smul_eq_mul]
  ring

lemma integral_V_perturb (hM : M.Standing) (h : PertOK M f A a b ε) :
    ∫ p, M.V p.1 p.2 ∂(perturb f A a b ε) = ∫ p, M.V p.1 p.2 ∂f +
      ∫ p in A, (a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) - (a + b) * M.V p.1 p.2) ∂f := by
  have := integral_perturb M f A a b ε hM h (fun p => M.V p.1 p.2) hM.V_meas hM.V_bdd
  rw [this]
  simp only [shiftT, sub_eq_add_neg]

lemma perturb_inDelta (hM : M.Standing) (h : PertOK M f A a b ε) :
    M.InDeltaMu0 (perturb f A a b ε) := by
  haveI := h.hf.1
  have hab1 : 0 ≤ 1 - a - b := by linarith [h.hab]
  refine ⟨⟨?_⟩, ?_, fun θ => ?_⟩
  · unfold perturb
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply (pert_measurable_shiftT _) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter]
    rw [add_assoc, add_assoc, ← add_mul, ← add_mul, ← ENNReal.ofReal_add h.ha h.hb,
      ← ENNReal.ofReal_add hab1 (by linarith [h.ha, h.hb]),
      show 1 - a - b + (a + b) = 1 by ring, ENNReal.ofReal_one, one_mul]
    rw [add_comm, measure_add_measure_compl h.hA, measure_univ]
  · have hDm := pert_measurableSet_D M
    have h1 : (f.restrict Aᶜ) M.Dᶜ = 0 := by
      rw [Measure.restrict_apply hDm.compl]; exact measure_mono_null inter_subset_left h.hf.2.1
    have h2 : (f.restrict A) M.Dᶜ = 0 := by
      rw [Measure.restrict_apply hDm.compl,
        Set.eq_empty_of_forall_notMem (s := M.Dᶜ ∩ A) (fun p hp => hp.1 (h.hAD hp.2)), measure_empty]
    have h3 : ∀ c, (c = ε ∨ c = -ε) → ((f.restrict A).map (shiftT c)) M.Dᶜ = 0 := by
      intro c hc
      rw [Measure.map_apply (pert_measurable_shiftT c) hDm.compl,
        Measure.restrict_apply ((pert_measurable_shiftT c) hDm.compl)]
      rw [Set.eq_empty_of_forall_notMem (s := shiftT c ⁻¹' M.Dᶜ ∩ A) (fun p hp => ?_), measure_empty]
      have := pert_shift_mem h hp.2
      rcases hc with rfl | rfl
      · exact hp.1 this.2
      · exact hp.1 this.1
    unfold perturb
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, h1, h2,
      h3 ε (Or.inl rfl), h3 (-ε) (Or.inr rfl), smul_zero, add_zero]
  · have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
      (measurable_pi_apply θ).comp measurable_fst
    have hbd : ∃ C, ∀ p ∈ M.D, |(fun p : (Θ → ℝ) × ℝ => p.1 θ) p| ≤ C := by
      refine ⟨1, fun p hp => ?_⟩
      have h0 : 0 ≤ p.1 θ := hp.1.1 θ
      have h1 : p.1 θ ≤ 1 := by
        rw [← hp.1.2]
        exact Finset.single_le_sum (fun i _ => hp.1.1 i) (Finset.mem_univ θ)
      simp only [abs_le]; constructor <;> linarith
    rw [integral_perturb M f A a b ε hM h _ hmeas hbd]
    simp only [shiftT]
    have hz : ∀ p : (Θ → ℝ) × ℝ, a * p.1 θ + b * p.1 θ - (a + b) * p.1 θ = 0 := fun p => by ring
    simp only [hz, integral_zero, add_zero]
    exact h.hf.2.2 θ

lemma pert_setIntegral (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ)
    (φ : (Θ → ℝ) × ℝ → ℝ) (hφ : Measurable φ) (hφb : ∃ C, ∀ p ∈ M.D, |φ p| ≤ C) :
    ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, φ p ∂(perturb f A a b ε) =
      ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, φ p ∂f +
      ∫ p in A, (a * (if t < p.2 - ε then φ (p.1, p.2 - ε) else 0) +
        b * (if t < p.2 + ε then φ (p.1, p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then φ p else 0)) ∂f := by
  have hS : MeasurableSet {p : (Θ → ℝ) × ℝ | t < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  obtain ⟨C, hC⟩ := hφb
  have hgb : ∃ C, ∀ p ∈ M.D, |({p : (Θ → ℝ) × ℝ | t < p.2}.indicator φ) p| ≤ C := by
    refine ⟨max C 0, fun p hp => ?_⟩
    rw [Set.indicator_apply]
    split_ifs
    · exact (hC p hp).trans (le_max_left _ _)
    · simp
  rw [← integral_indicator hS, ← integral_indicator hS,
    integral_perturb M f A a b ε hM h _ (hφ.indicator hS) hgb]
  congr 1

lemma contValue_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ) :
    M.contValue (perturb f A a b ε) t = M.contValue f t +
      ∫ p in A, (a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0) +
        b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then M.U p.1 p.2 else 0)) ∂f := by
  exact pert_setIntegral M f A a b ε hM h t (fun p => M.U p.1 p.2) hM.U_meas hM.U_bdd

lemma contBelief_perturb (hM : M.Standing) (h : PertOK M f A a b ε) (t : ℝ) (θ : Θ) :
    contBelief (perturb f A a b ε) t θ = contBelief f t θ +
      ∫ p in A, (a * (if t < p.2 - ε then p.1 θ else 0) +
        b * (if t < p.2 + ε then p.1 θ else 0) -
        (a + b) * (if t < p.2 then p.1 θ else 0)) ∂f := by
  have hmeas : Measurable (fun p : (Θ → ℝ) × ℝ => p.1 θ) :=
    (measurable_pi_apply θ).comp measurable_fst
  have hbd : ∃ C, ∀ p ∈ M.D, |(fun p : (Θ → ℝ) × ℝ => p.1 θ) p| ≤ C := by
    refine ⟨1, fun p hp => ?_⟩
    have h0 : 0 ≤ p.1 θ := hp.1.1 θ
    have h1 : p.1 θ ≤ 1 := by
      rw [← hp.1.2]
      exact Finset.single_le_sum (fun i _ => hp.1.1 i) (Finset.mem_univ θ)
    simp only [abs_le]; constructor <;> linarith
  exact pert_setIntegral M f A a b ε hM h t (fun p => p.1 θ) hmeas hbd

end PERT

end PersuasionStopping.T3


open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping.T3
open Model

/-! ### Real-variable convexity helpers -/

lemma main_hasDerivAt {g g1 : ℝ → ℝ} {Tb : ℝ}
    (h : ∀ t ∈ Icc 0 Tb, HasDerivWithinAt g (g1 t) (Icc 0 Tb) t) {x : ℝ} (hx : x ∈ Ioo 0 Tb) :
    HasDerivAt g (g1 x) x :=
  (h x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)

lemma main_contOn {g g1 : ℝ → ℝ} {Tb : ℝ}
    (h : ∀ t ∈ Icc 0 Tb, HasDerivWithinAt g (g1 t) (Icc 0 Tb) t) : ContinuousOn g (Icc 0 Tb) :=
  fun t ht => (h t ht).continuousWithinAt

lemma main_convex {g g1 g2 : ℝ → ℝ} {Tb : ℝ}
    (h : ∀ t ∈ Icc 0 Tb, HasDerivWithinAt g (g1 t) (Icc 0 Tb) t ∧
      HasDerivWithinAt g1 (g2 t) (Icc 0 Tb) t)
    (hpos : ∀ t ∈ Icc 0 Tb, 0 ≤ g2 t) : ConvexOn ℝ (Icc 0 Tb) g := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 Tb) (main_contOn fun t ht => (h t ht).1)
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (main_hasDerivAt (fun t ht => (h t ht).1) hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (main_hasDerivAt (fun t ht => (h t ht).2) hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact hpos x (Ioo_subset_Icc_self hx)

lemma main_strictMono {g g1 : ℝ → ℝ} {Tb : ℝ}
    (h : ∀ t ∈ Icc 0 Tb, HasDerivWithinAt g (g1 t) (Icc 0 Tb) t)
    (hpos : ∀ t ∈ Icc 0 Tb, 0 < g1 t) : StrictMonoOn g (Icc 0 Tb) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 Tb) (main_contOn h)
  intro x hx
  rw [interior_Icc] at hx
  rw [(main_hasDerivAt h hx).deriv]
  exact hpos x (Ioo_subset_Icc_self hx)

lemma main_strictConvex {g g1 g2 : ℝ → ℝ} {Tb : ℝ}
    (h : ∀ t ∈ Icc 0 Tb, HasDerivWithinAt g (g1 t) (Icc 0 Tb) t ∧
      HasDerivWithinAt g1 (g2 t) (Icc 0 Tb) t)
    (hpos : ∀ t ∈ Icc 0 Tb, 0 < g2 t) : StrictConvexOn ℝ (Icc 0 Tb) g := by
  apply StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 Tb) (main_contOn fun t ht => (h t ht).1)
  rw [interior_Icc]
  have hm : StrictMonoOn g1 (Icc 0 Tb) := main_strictMono (fun t ht => (h t ht).2) hpos
  intro x hx y hy hxy
  rw [(main_hasDerivAt (fun t ht => (h t ht).1) hx).deriv,
    (main_hasDerivAt (fun t ht => (h t ht).1) hy).deriv]
  exact hm (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy

/-- Second difference of a convex function is nonnegative. -/
lemma main_sd_nonneg {g : ℝ → ℝ} {Tb : ℝ} (hg : ConvexOn ℝ (Icc 0 Tb) g) {τ ε : ℝ}
    (h1 : 0 ≤ τ - ε) (h2 : τ + ε ≤ Tb) (hε : 0 ≤ ε) :
    0 ≤ g (τ - ε) + g (τ + ε) - 2 * g τ := by
  have hm1 : τ - ε ∈ Icc 0 Tb := ⟨h1, by linarith⟩
  have hm2 : τ + ε ∈ Icc 0 Tb := ⟨by linarith, h2⟩
  have := hg.2 hm1 hm2 (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  have he : (1/2 : ℝ) • (τ - ε) + (1/2 : ℝ) • (τ + ε) = τ := by simp [smul_eq_mul]; ring
  rw [he] at this
  simp only [smul_eq_mul] at this
  linarith

lemma main_sd_pos {g : ℝ → ℝ} {Tb : ℝ} (hg : StrictConvexOn ℝ (Icc 0 Tb) g) {τ ε : ℝ}
    (h1 : 0 ≤ τ - ε) (h2 : τ + ε ≤ Tb) (hε : 0 < ε) :
    0 < g (τ - ε) + g (τ + ε) - 2 * g τ := by
  have hm1 : τ - ε ∈ Icc 0 Tb := ⟨h1, by linarith⟩
  have hm2 : τ + ε ∈ Icc 0 Tb := ⟨by linarith, h2⟩
  have := hg.2 hm1 hm2 (by linarith : τ - ε ≠ τ + ε) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) + 1/2 = 1)
  have he : (1/2 : ℝ) • (τ - ε) + (1/2 : ℝ) • (τ + ε) = τ := by simp [smul_eq_mul]; ring
  rw [he] at this
  simp only [smul_eq_mul] at this
  linarith

/-! ### Measure helpers -/

section Meas
variable {Θ : Type} [Fintype Θ]

lemma main_measD (M : Model Θ) : MeasurableSet M.D :=
  (isClosed_stdSimplex ℝ Θ).measurableSet.prod measurableSet_Icc

lemma main_abs3 (x y z : ℝ) : |x + y - z| ≤ |x| + |y| + |z| := by
  rw [abs_le]
  constructor <;> linarith [neg_abs_le x, neg_abs_le y, neg_abs_le z, le_abs_self x,
    le_abs_self y, le_abs_self z]

lemma main_ite_abs {P : Prop} [Decidable P] {x C : ℝ} (hC0 : 0 ≤ C) (hx : P → |x| ≤ C) :
    |(if P then x else 0)| ≤ C := by
  split_ifs with h
  · exact hx h
  · simpa using hC0

lemma main_shift_mem (M : Model Θ) {p : (Θ → ℝ) × ℝ} (hp : p ∈ M.D) {s : ℝ}
    (hs0 : 0 ≤ p.2 + s) (hs1 : p.2 + s ≤ M.Tbar) : (p.1, p.2 + s) ∈ M.D :=
  ⟨hp.1, hs0, hs1⟩

lemma main_simplex_le_one {μ : Θ → ℝ} (hμ : μ ∈ stdSimplex ℝ Θ) (θ : Θ) : |μ θ| ≤ 1 := by
  rw [abs_of_nonneg (hμ.1 θ)]
  have := Finset.single_le_sum (fun i _ => hμ.1 i) (Finset.mem_univ θ)
  rw [hμ.2] at this; exact this

lemma main_real_le_one (M : Model Θ) {f : Measure ((Θ → ℝ) × ℝ)} (hf : M.InDeltaMu0 f)
    (A : Set ((Θ → ℝ) × ℝ)) : f.real A ≤ 1 := by
  haveI := hf.1
  have : f.real A ≤ f.real univ := measureReal_mono (subset_univ A)
  simpa using this

end Meas

/-! ### Slack of the perturbation -/

section Pert
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}
  {A : Set ((Θ → ℝ) × ℝ)} {a b ε : ℝ}

lemma main_before (hM : M.Standing) (h : PertOK M f A a b ε) {lo : ℝ}
    (hlo : ∀ p ∈ A, lo ≤ p.2) {t : ℝ} (ht : t < lo - ε) :
    M.slack (perturb f A a b ε) t = M.slack f t +
      ∫ p in A, (a * M.U p.1 (p.2 - ε) + b * M.U p.1 (p.2 + ε) - (a + b) * M.U p.1 p.2) ∂f := by
  have hx : contBelief (perturb f A a b ε) t = contBelief f t := by
    funext θ
    rw [contBelief_perturb M f A a b ε hM h t θ]
    rw [setIntegral_congr_fun h.hA (g := fun _ => (0:ℝ)) (fun p hp => by
      have h1 := hlo p hp
      simp only
      rw [if_pos (by linarith), if_pos (by linarith [h.hε]), if_pos (by linarith [h.hε])]
      ring)]
    simp
  unfold slack
  rw [hx, contValue_perturb M f A a b ε hM h t]
  rw [setIntegral_congr_fun h.hA (g := fun p => a * M.U p.1 (p.2 - ε) + b * M.U p.1 (p.2 + ε) -
      (a + b) * M.U p.1 p.2) (fun p hp => by
      have h1 := hlo p hp
      simp only
      rw [if_pos (by linarith), if_pos (by linarith [h.hε]), if_pos (by linarith [h.hε])])]
  ring

lemma main_after (hM : M.Standing) (h : PertOK M f A a b ε) {hi : ℝ}
    (hhi : ∀ p ∈ A, p.2 ≤ hi) {t : ℝ} (ht : hi + ε ≤ t) :
    M.slack (perturb f A a b ε) t = M.slack f t := by
  have hx : contBelief (perturb f A a b ε) t = contBelief f t := by
    funext θ
    rw [contBelief_perturb M f A a b ε hM h t θ]
    rw [setIntegral_congr_fun h.hA (g := fun _ => (0:ℝ)) (fun p hp => by
      have h1 := hhi p hp
      simp only
      rw [if_neg (by linarith [h.hε]), if_neg (by linarith [h.hε]), if_neg (by linarith [h.hε])]
      ring)]
    simp
  unfold slack
  rw [hx, contValue_perturb M f A a b ε hM h t]
  rw [setIntegral_congr_fun h.hA (g := fun _ => (0:ℝ)) (fun p hp => by
      have h1 := hhi p hp
      simp only
      rw [if_neg (by linarith [h.hε]), if_neg (by linarith [h.hε]), if_neg (by linarith [h.hε])]
      ring)]
  simp

lemma main_lower (hM : M.Standing) (h : PertOK M f A a b ε) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ p ∈ M.D, |M.U p.1 p.2| ≤ C) (t : ℝ) :
    M.slack f t - 2 * (a + b) * C -
        |M.Uhom (contBelief (perturb f A a b ε) t) t - M.Uhom (contBelief f t) t| ≤
      M.slack (perturb f A a b ε) t ∧
    ∀ θ, |contBelief (perturb f A a b ε) t θ - contBelief f t θ| ≤ 2 * (a + b) := by
  have hab := add_nonneg h.ha h.hb
  have hreal := main_real_le_one M h.hf A
  have hfin : f A < ∞ := by haveI := h.hf.1; exact measure_lt_top f A
  have hsh : ∀ p ∈ A, (p.1, p.2 - ε) ∈ M.D ∧ (p.1, p.2 + ε) ∈ M.D ∧ p ∈ M.D := by
    intro p hp
    have hD := h.hAD hp
    obtain ⟨h1, h2⟩ := h.hAT p hp
    refine ⟨⟨hD.1, show 0 ≤ p.2 - ε by linarith, show p.2 - ε ≤ M.Tbar by linarith [hD.2.2, h.hε]⟩,
      ⟨hD.1, show 0 ≤ p.2 + ε by linarith [hD.2.1, h.hε], h2⟩, hD⟩
  constructor
  · have hI : |∫ p in A, (a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0) +
        b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then M.U p.1 p.2 else 0)) ∂f| ≤ 2 * (a + b) * C := by
      have := norm_setIntegral_le_of_norm_le_const (μ := f) (C := 2 * (a + b) * C) hfin
        (f := fun p => a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0) +
        b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then M.U p.1 p.2 else 0)) (fun p hp => by
          obtain ⟨m1, m2, m3⟩ := hsh p hp
          have e1 := main_ite_abs (P := t < p.2 - ε) hC0 (fun _ => hC _ m1)
          have e2 := main_ite_abs (P := t < p.2 + ε) hC0 (fun _ => hC _ m2)
          have e3 := main_ite_abs (P := t < p.2) hC0 (fun _ => hC _ m3)
          rw [Real.norm_eq_abs]
          calc _ ≤ |a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0)| +
                |b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0)| +
                |(a + b) * (if t < p.2 then M.U p.1 p.2 else 0)| := main_abs3 _ _ _
            _ ≤ a * C + b * C + (a + b) * C := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h.ha, abs_of_nonneg h.hb,
                  abs_of_nonneg hab]
                have := mul_le_mul_of_nonneg_left e1 h.ha
                have := mul_le_mul_of_nonneg_left e2 h.hb
                have := mul_le_mul_of_nonneg_left e3 hab
                linarith
            _ = 2 * (a + b) * C := by ring)
      rw [Real.norm_eq_abs] at this
      calc _ ≤ 2 * (a + b) * C * f.real A := this
        _ ≤ 2 * (a + b) * C * 1 := by gcongr
        _ = _ := by ring
    have e := contValue_perturb M f A a b ε hM h t
    unfold slack
    rw [e]
    have := neg_abs_le (∫ p in A, (a * (if t < p.2 - ε then M.U p.1 (p.2 - ε) else 0) +
        b * (if t < p.2 + ε then M.U p.1 (p.2 + ε) else 0) -
        (a + b) * (if t < p.2 then M.U p.1 p.2 else 0)) ∂f)
    have := le_abs_self (M.Uhom (contBelief (perturb f A a b ε) t) t - M.Uhom (contBelief f t) t)
    linarith
  · intro θ
    rw [contBelief_perturb M f A a b ε hM h t θ, add_sub_cancel_left]
    have := norm_setIntegral_le_of_norm_le_const (μ := f) (C := 2 * (a + b)) hfin
        (f := fun p => a * (if t < p.2 - ε then p.1 θ else 0) +
        b * (if t < p.2 + ε then p.1 θ else 0) -
        (a + b) * (if t < p.2 then p.1 θ else 0)) (fun p hp => by
          have m := (h.hAD hp).1
          have e1 := main_ite_abs (P := t < p.2 - ε) zero_le_one (fun _ => main_simplex_le_one m θ)
          have e2 := main_ite_abs (P := t < p.2 + ε) zero_le_one (fun _ => main_simplex_le_one m θ)
          have e3 := main_ite_abs (P := t < p.2) zero_le_one (fun _ => main_simplex_le_one m θ)
          rw [Real.norm_eq_abs]
          calc _ ≤ |a * (if t < p.2 - ε then p.1 θ else 0)| +
                |b * (if t < p.2 + ε then p.1 θ else 0)| +
                |(a + b) * (if t < p.2 then p.1 θ else 0)| := main_abs3 _ _ _
            _ ≤ a * 1 + b * 1 + (a + b) * 1 := by
                rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h.ha, abs_of_nonneg h.hb,
                  abs_of_nonneg hab]
                have := mul_le_mul_of_nonneg_left e1 h.ha
                have := mul_le_mul_of_nonneg_left e2 h.hb
                have := mul_le_mul_of_nonneg_left e3 hab
                linarith
            _ = 2 * (a + b) := by ring)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ 2 * (a + b) * f.real A := this
      _ ≤ 2 * (a + b) * 1 := by gcongr
      _ = _ := by ring

end Pert

/-! ### Integrability, curvature, smallness, feasibility and gain -/

section Core
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}

lemma main_intOn (hf : M.InDeltaMu0 f) {A : Set ((Θ → ℝ) × ℝ)} (hA : MeasurableSet A)
    (g : (Θ → ℝ) × ℝ → (Θ → ℝ) × ℝ) (hg : Measurable g) (hgD : ∀ p ∈ A, g p ∈ M.D)
    (W : (Θ → ℝ) → ℝ → ℝ) (hW : Measurable (Function.uncurry W))
    (hWb : ∃ C, ∀ p ∈ M.D, |W p.1 p.2| ≤ C) :
    IntegrableOn (fun p => W (g p).1 (g p).2) A f := by
  haveI := hf.1
  obtain ⟨C, hC⟩ := hWb
  refine IntegrableOn.of_bound (measure_lt_top f A) ?_ C ?_
  · exact (hW.comp hg).aestronglyMeasurable
  · exact ae_restrict_of_forall_mem hA fun p hp => by
      rw [Real.norm_eq_abs]; exact hC _ (hgD p hp)

lemma main_mshift (s : ℝ) : Measurable (fun p : (Θ → ℝ) × ℝ => (p.1, p.2 + s)) :=
  measurable_fst.prodMk (measurable_snd.add_const s)

lemma main_mshift' (s : ℝ) : Measurable (fun p : (Θ → ℝ) × ℝ => (p.1, p.2 - s)) :=
  measurable_fst.prodMk (measurable_snd.sub_const s)

/-- Shifted points of `A` stay in `D`. -/
lemma main_shiftD {A : Set ((Θ → ℝ) × ℝ)} (hAD : A ⊆ M.D) {ε : ℝ} (hε : 0 ≤ ε)
    (hAT : ∀ p ∈ A, ε ≤ p.2 ∧ p.2 + ε ≤ M.Tbar) :
    (∀ p ∈ A, (p.1, p.2 - ε) ∈ M.D) ∧ (∀ p ∈ A, (p.1, p.2 + ε) ∈ M.D) := by
  constructor
  · intro p hp
    have hD := hAD hp
    exact ⟨hD.1, show 0 ≤ p.2 - ε by linarith [(hAT p hp).1],
      show p.2 - ε ≤ M.Tbar by linarith [hD.2.2]⟩
  · intro p hp
    have hD := hAD hp
    exact ⟨hD.1, show 0 ≤ p.2 + ε by linarith [hD.2.1], (hAT p hp).2⟩

variable [DecidableEq Θ]

lemma main_curv (hM : M.Standing) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (hf : M.InDeltaMu0 f) {A : Set ((Θ → ℝ) × ℝ)} (hA : MeasurableSet A) (hAD : A ⊆ M.D)
    {ε : ℝ} (hε : 0 < ε) (hAT : ∀ p ∈ A, ε ≤ p.2 ∧ p.2 + ε ≤ M.Tbar) (hA0 : 0 < f A) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ p ∈ A, 0 < (M.V p.1 (p.2 - ε) + M.V p.1 (p.2 + ε) - 2 * M.V p.1 p.2) +
          c * (M.V p.1 (p.2 + ε) - M.V p.1 p.2)) ∧
      0 ≤ ∫ p in A, ((M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) - 2 * M.U p.1 p.2) +
          c * (M.U p.1 (p.2 + ε) - M.U p.1 p.2)) ∂f := by
  have hT : M.T = Icc 0 M.Tbar := rfl
  have hle : ∀ p ∈ A, 0 ≤ p.2 - ε ∧ p.2 + ε ≤ M.Tbar := fun p hp =>
    ⟨by linarith [(hAT p hp).1], (hAT p hp).2⟩
  have hUc : ∀ μ ∈ stdSimplex ℝ Θ, ConvexOn ℝ (Icc 0 M.Tbar) (M.U μ) ∨ True := fun _ _ => Or.inr trivial
  clear hUc
  obtain ⟨hsm, hsp⟩ := main_shiftD hAD hε.le hAT
  have iUm := main_intOn hf hA _ (main_mshift' ε) hsm M.U hM.U_meas hM.U_bdd
  have iUp := main_intOn hf hA _ (main_mshift ε) hsp M.U hM.U_meas hM.U_bdd
  have iU0 := main_intOn hf hA id measurable_id (fun p hp => hAD hp) M.U hM.U_meas hM.U_bdd
  simp only [id] at iU0
  rcases hcurv with hc | hc
  · refine ⟨0, le_rfl, fun p hp => ?_, ?_⟩
    · have hsc := main_strictConvex (g := M.V p.1) (Tb := M.Tbar) (hV p.1 (hAD hp).1)
        (fun t ht => (hc p.1 (hAD hp).1 t ht).1)
      have := main_sd_pos hsc (hle p hp).1 (hle p hp).2 hε
      simpa using this
    · apply setIntegral_nonneg hA
      intro p hp
      have hcv := main_convex (g := M.U p.1) (Tb := M.Tbar) (hU p.1 (hAD hp).1)
        (fun t ht => (hc p.1 (hAD hp).1 t ht).2)
      have := main_sd_nonneg hcv (hle p hp).1 (hle p hp).2 hε.le
      simpa using this
  · set S := ∫ p in A, (M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) - 2 * M.U p.1 p.2) ∂f with hS
    set B := ∫ p in A, (M.U p.1 (p.2 + ε) - M.U p.1 p.2) ∂f with hB
    have iS : IntegrableOn (fun p => M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) - 2 * M.U p.1 p.2) A f :=
      (iUm.add iUp).sub (iU0.const_mul 2)
    have iB : IntegrableOn (fun p => M.U p.1 (p.2 + ε) - M.U p.1 p.2) A f := iUp.sub iU0
    have hSpos : 0 < S := by
      have hpos : ∀ p ∈ A, 0 < M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) - 2 * M.U p.1 p.2 := by
        intro p hp
        have hsc := main_strictConvex (g := M.U p.1) (Tb := M.Tbar) (hU p.1 (hAD hp).1)
          (fun t ht => (hc p.1 (hAD hp).1 t ht).2.2)
        exact main_sd_pos hsc (hle p hp).1 (hle p hp).2 hε
      rw [hS, setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem hA fun p hp => (hpos p hp).le) iS]
      rwa [Set.inter_eq_right.2 (show A ⊆ Function.support
        (fun p => M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) - 2 * M.U p.1 p.2) from
          fun p hp => Function.mem_support.2 (hpos p hp).ne')]
    refine ⟨S / (|B| + 1), by positivity, fun p hp => ?_, ?_⟩
    · have hcv := main_convex (g := M.V p.1) (Tb := M.Tbar) (hV p.1 (hAD hp).1)
        (fun t ht => (hc p.1 (hAD hp).1 t ht).2.1)
      have h1 := main_sd_nonneg hcv (hle p hp).1 (hle p hp).2 hε.le
      have hmono := main_strictMono (g := M.V p.1) (Tb := M.Tbar) (fun t ht => (hV p.1 (hAD hp).1 t ht).1)
        (fun t ht => (hc p.1 (hAD hp).1 t ht).1)
      have h2 : M.V p.1 p.2 < M.V p.1 (p.2 + ε) :=
        hmono ⟨(hAD hp).2.1, (hAD hp).2.2⟩ ⟨by linarith [(hAD hp).2.1], (hAT p hp).2⟩
          (by linarith)
      have : 0 < S / (|B| + 1) * (M.V p.1 (p.2 + ε) - M.V p.1 p.2) :=
        mul_pos (by positivity) (by linarith)
      linarith
    · rw [integral_add iS (iB.const_mul _), integral_const_mul, ← hS, ← hB]
      have hB1 : -|B| ≤ B := neg_abs_le B
      have hq : S / (|B| + 1) * |B| ≤ S := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg B]
      have : S / (|B| + 1) * (-|B|) ≤ S / (|B| + 1) * B :=
        mul_le_mul_of_nonneg_left hB1 (by positivity)
      linarith

end Core

section Improve
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}

lemma main_small (hM : M.Standing) (h2 : M.Assumption2) {η : ℝ} (hη : 0 < η) :
    ∃ s > 0, ∀ (A : Set ((Θ → ℝ) × ℝ)) (a b ε : ℝ), PertOK M f A a b ε → a + b ≤ s →
      ∀ t ∈ M.T, M.slack f t - η ≤ M.slack (perturb f A a b ε) t := by
  obtain ⟨C0, hC0⟩ := hM.U_bdd
  set C := max C0 0 with hCdef
  have hC : ∀ p ∈ M.D, |M.U p.1 p.2| ≤ C := fun p hp => (hC0 p hp).trans (le_max_left _ _)
  have hCnn : 0 ≤ C := le_max_right _ _
  obtain ⟨δ, hδ, hunif⟩ := uhom_unifCont M hM h2 (η / 2) (by linarith)
  refine ⟨min (δ / 4) (η / (4 * (C + 1))), lt_min (by linarith) (by positivity), ?_⟩
  intro A a b ε h hs t ht
  have hab := add_nonneg h.ha h.hb
  have hs1 : a + b ≤ δ / 4 := hs.trans (min_le_left _ _)
  have hs2 : a + b ≤ η / (4 * (C + 1)) := hs.trans (min_le_right _ _)
  obtain ⟨hlow, hdiff⟩ := main_lower hM h hCnn hC t
  have hx := contBelief_nonneg M f h.hf t
  have hx' := contBelief_nonneg M _ (perturb_inDelta M f A a b ε hM h) t
  have hU := hunif _ _ hx'.1 hx.1 hx'.2 hx.2 (fun θ => by linarith [hdiff θ]) t ht
  have hCb : 2 * (a + b) * C ≤ η / 2 := by
    have : (a + b) * (4 * (C + 1)) ≤ η := by
      rw [le_div_iff₀ (by positivity)] at hs2; exact hs2
    nlinarith
  linarith

lemma main_gain (hM : M.Standing) {A : Set ((Θ → ℝ) × ℝ)} {a b ε : ℝ}
    (h : PertOK M f A a b ε) (hA0 : 0 < f A)
    (hpos : ∀ p ∈ A, 0 < a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) - (a + b) * M.V p.1 p.2) :
    ∫ p, M.V p.1 p.2 ∂f < ∫ p, M.V p.1 p.2 ∂(perturb f A a b ε) := by
  rw [integral_V_perturb M f A a b ε hM h]
  obtain ⟨hsm, hsp⟩ := main_shiftD h.hAD h.hε h.hAT
  have iVm := main_intOn h.hf h.hA _ (main_mshift' ε) hsm M.V hM.V_meas hM.V_bdd
  have iVp := main_intOn h.hf h.hA _ (main_mshift ε) hsp M.V hM.V_meas hM.V_bdd
  have iV0 := main_intOn h.hf h.hA id measurable_id (fun p hp => h.hAD hp) M.V hM.V_meas hM.V_bdd
  simp only [id] at iV0
  have iS : IntegrableOn (fun p => a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) -
      (a + b) * M.V p.1 p.2) A f :=
    ((iVm.const_mul a).add (iVp.const_mul b)).sub (iV0.const_mul (a + b))
  have : 0 < ∫ p in A, (a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) - (a + b) * M.V p.1 p.2) ∂f := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem h.hA fun p hp => (hpos p hp).le) iS]
    rwa [Set.inter_eq_right.2 (show A ⊆ Function.support
      (fun p => a * M.V p.1 (p.2 - ε) + b * M.V p.1 (p.2 + ε) - (a + b) * M.V p.1 p.2) from
        fun p hp => Function.mem_support.2 (hpos p hp).ne')]
  linarith

lemma main_occ (hM : M.Standing) {A : Set ((Θ → ℝ) × ℝ)} {a b ε : ℝ}
    (h : PertOK M f A a b ε) (hocc : M.OCC f) {lo hi : ℝ}
    (hA : ∀ p ∈ A, lo ≤ p.2 ∧ p.2 ≤ hi)
    (hbef : 0 ≤ ∫ p in A, (a * M.U p.1 (p.2 - ε) + b * M.U p.1 (p.2 + ε) - (a + b) * M.U p.1 p.2) ∂f)
    (hwin : ∀ t ∈ M.Tint, lo - ε ≤ t → t < hi + ε → 0 ≤ M.slack (perturb f A a b ε) t) :
    M.OCC (perturb f A a b ε) := by
  intro t ht
  by_cases h1 : t < lo - ε
  · rw [main_before hM h (fun p hp => (hA p hp).1) h1]
    linarith [hocc t ht]
  · by_cases h2 : t < hi + ε
    · exact hwin t ht (not_lt.1 h1) h2
    · rw [main_after hM h (fun p hp => (hA p hp).2) (not_lt.1 h2)]
      exact hocc t ht

variable [DecidableEq Θ]

lemma main_improve (hM : M.Standing) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (hf : M.SolvesR f) {A : Set ((Θ → ℝ) × ℝ)} (hA : MeasurableSet A) (hAD : A ⊆ M.D)
    {lo hi : ℝ} (hAlh : ∀ p ∈ A, lo ≤ p.2 ∧ p.2 ≤ hi)
    {ε : ℝ} (hε : 0 < ε) (hAT : ∀ p ∈ A, ε ≤ p.2 ∧ p.2 + ε ≤ M.Tbar) (hA0 : 0 < f A)
    (hwin : ∃ s > 0, ∀ a b : ℝ, 0 < a → a ≤ b → a + b ≤ s → a + b ≤ 1 →
      PertOK M f A a b ε →
      ∀ t ∈ M.Tint, lo - ε ≤ t → t < hi + ε → 0 ≤ M.slack (perturb f A a b ε) t) : False := by
  obtain ⟨c, hc0, hcV, hcU⟩ := main_curv hM U1 U2 V1 V2 hU hV hcurv hf.1.1 hA hAD hε hAT hA0
  obtain ⟨s, hs, hwin⟩ := hwin
  set s' := min s 1 with hs'
  have hs'pos : 0 < s' := lt_min hs one_pos
  set q := s' / (2 * (2 + c)) with hq
  have hqpos : 0 < q := by positivity
  have hsum : q + q * (1 + c) = s' / 2 := by
    rw [hq]; field_simp; ring
  have hab1 : q + q * (1 + c) ≤ 1 := by rw [hsum]; linarith [min_le_right s 1]
  have habs : q + q * (1 + c) ≤ s := by rw [hsum]; linarith [min_le_left s 1]
  have h : PertOK M f A q (q * (1 + c)) ε :=
    { hf := hf.1.1, hA := hA, hAD := hAD, hε := hε.le, hAT := hAT, ha := hqpos.le,
      hb := by positivity, hab := hab1 }
  have hbef : 0 ≤ ∫ p in A, (q * M.U p.1 (p.2 - ε) + q * (1 + c) * M.U p.1 (p.2 + ε) -
      (q + q * (1 + c)) * M.U p.1 p.2) ∂f := by
    rw [setIntegral_congr_fun hA (g := fun p => q * ((M.U p.1 (p.2 - ε) + M.U p.1 (p.2 + ε) -
        2 * M.U p.1 p.2) + c * (M.U p.1 (p.2 + ε) - M.U p.1 p.2))) (fun p _ => by simp only; ring),
      integral_const_mul]
    exact mul_nonneg hqpos.le hcU
  have hocc := main_occ hM h hf.1.2 hAlh hbef
    (hwin q (q * (1 + c)) hqpos (by nlinarith) habs hab1 h)
  have hgain := main_gain hM h hA0 (fun p hp => by
    have := hcV p hp
    have e : q * M.V p.1 (p.2 - ε) + q * (1 + c) * M.V p.1 (p.2 + ε) -
        (q + q * (1 + c)) * M.V p.1 p.2 = q * ((M.V p.1 (p.2 - ε) + M.V p.1 (p.2 + ε) -
        2 * M.V p.1 p.2) + c * (M.V p.1 (p.2 + ε) - M.V p.1 p.2)) := by ring
    rw [e]; exact mul_pos hqpos this)
  have := hf.2 _ ⟨perturb_inDelta M f A _ _ ε hM h, hocc⟩
  linarith

end Improve

section Slack
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}

/-- `G` has a positive minimum on a compact interval of `(0, Tbar)` where it is positive. -/
lemma main_pos_min (hM : M.Standing) (h2 : M.Assumption2) (hf : M.InDeltaMu0 f) {c d : ℝ}
    (hc : 0 < c) (hd : d < M.Tbar) (hcd : c ≤ d) (hpos : ∀ u ∈ Icc c d, 0 < M.slack f u) :
    ∃ η > 0, ∀ u ∈ Icc c d, η ≤ M.slack f u := by
  have hlsc : LowerSemicontinuousOn (M.slack f) (Icc c d) := by
    intro x hx y hy
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    rw [← nhdsLT_sup_nhdsGE, Filter.eventually_sup]
    have hxT : x ∈ M.T := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    constructor
    · have hl := slack_leftLim M hM h2 f hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hle := slack_le_slackLeft M hM f hf x hxT
      exact hl.eventually (lt_mem_nhds (by linarith))
    · have hr := slack_rightCont M hM h2 f hf x ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hr.eventually (lt_mem_nhds hy)
  obtain ⟨u, hu, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨c, left_mem_Icc.2 hcd⟩
    isCompact_Icc hlsc
  exact ⟨M.slack f u, hpos u hu, fun v hv => hmin hv⟩

/-- Positive mass in `(t, r)` gives positive mass in a subwindow `(a', b')` with `t < a' < b' < r`. -/
lemma main_window {t r : ℝ} (h : 0 < f {p | p.2 ∈ Ioo t r}) :
    ∃ a' b', t < a' ∧ a' < b' ∧ b' < r ∧ 0 < f {p | p.2 ∈ Ioo a' b'} := by
  by_contra hne
  push Not at hne
  have htr : t < r := by
    by_contra hh
    have : {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo t r} = ∅ := by
      ext p; simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, mem_Ioo]
      intro ⟨h1, h2⟩; exact hh (h1.trans h2)
    rw [this] at h; simp at h
  set δ : ℕ → ℝ := fun n => (r - t) / (n + 3) with hδ
  have hδpos : ∀ n, 0 < δ n := fun n => div_pos (by linarith) (by positivity)
  have hδlt : ∀ n, δ n < (r - t) / 2 := fun n => by
    simp only [hδ]
    apply div_lt_div_of_pos_left (by linarith) (by norm_num)
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hnull : ∀ n : ℕ, f {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo (t + δ n) (r - δ n)} = 0 := by
    intro n
    exact le_antisymm (hne _ _ (by linarith [hδpos n]) (by linarith [hδlt n])
      (by linarith [hδpos n])) (zero_le)
  have hsub : {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo t r} ⊆
      ⋃ n : ℕ, {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo (t + δ n) (r - δ n)} := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    set m := min (p.2 - t) (r - p.2) with hm
    have hmpos : 0 < m := lt_min (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt ((r - t) / m)
    have hδn : δ n < m := by
      simp only [hδ]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hmpos] at hn
      nlinarith
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩
    · linarith [min_le_left (p.2 - t) (r - p.2)]
    · linarith [min_le_right (p.2 - t) (r - p.2)]
  have := measure_mono_null hsub (measure_iUnion_null hnull)
  rw [this] at h; exact lt_irrefl _ h

end Slack

section Atom
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}

lemma main_integrable (hf : M.InDeltaMu0 f) (W : (Θ → ℝ) → ℝ → ℝ)
    (hW : Measurable (Function.uncurry W)) (hWb : ∃ C, ∀ p ∈ M.D, |W p.1 p.2| ≤ C) :
    Integrable (fun p : (Θ → ℝ) × ℝ => W p.1 p.2) f := by
  haveI := hf.1
  obtain ⟨C, hC⟩ := hWb
  refine Integrable.of_bound hW.aestronglyMeasurable C ?_
  have hae : ∀ᵐ p ∂f, p ∈ M.D := by
    rw [ae_iff]; simpa [compl_def] using hf.2.1
  filter_upwards [hae] with p hp
  rw [Real.norm_eq_abs]; exact hC p hp

lemma main_atom_meas (M : Model Θ) (r : ℝ) :
    MeasurableSet ({p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D) :=
  (measurable_snd (measurableSet_singleton r)).inter (main_measD M)

/-- `∫_{τ ≥ r} g = ∫_{τ > r} g + ∫_{A} g` with `A = {τ = r} ∩ D`. -/
lemma main_split_int (hf : M.InDeltaMu0 f) (r : ℝ) (g : (Θ → ℝ) × ℝ → ℝ) (hg : Integrable g f) :
    ∫ p in {p : (Θ → ℝ) × ℝ | r ≤ p.2}, g p ∂f = ∫ p in {p : (Θ → ℝ) × ℝ | r < p.2}, g p ∂f +
      ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D, g p ∂f := by
  have hset : {p : (Θ → ℝ) × ℝ | r ≤ p.2} = {p | r < p.2} ∪ {p | p.2 = r} := by
    ext p; simp only [mem_setOf_eq, mem_union]
    constructor
    · intro h; rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr h.symm
    · rintro (h | h)
      · exact h.le
      · exact h.symm.le
  have hdisj : Disjoint {p : (Θ → ℝ) × ℝ | r < p.2} {p | p.2 = r} := by
    rw [Set.disjoint_left]; intro p h1 h2; simp only [mem_setOf_eq] at h1 h2; linarith
  rw [hset, setIntegral_union hdisj (measurable_snd (measurableSet_singleton r))
    hg.integrableOn hg.integrableOn]
  congr 1
  apply setIntegral_congr_set
  rw [ae_eq_set]
  constructor
  · apply measure_mono_null _ hf.2.1
    intro p hp; simp only [mem_diff, mem_inter_iff, not_and] at hp
    exact hp.2 hp.1
  · exact measure_mono_null (fun p hp => (hp.2 hp.1.1).elim) measure_empty

lemma main_split (hM : M.Standing) (hf : M.InDeltaMu0 f) (r : ℝ) :
    (∀ θ, contBeliefGe f r θ = contBelief f r θ +
      ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D, p.1 θ ∂f) ∧
    contValueGe M f r = M.contValue f r +
      ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D, M.U p.1 p.2 ∂f := by
  constructor
  · intro θ
    have hi := main_integrable hf (fun μ _ => μ θ) ((measurable_pi_apply θ).comp measurable_fst)
      ⟨1, fun p hp => main_simplex_le_one hp.1 θ⟩
    exact main_split_int hf r _ hi
  · exact main_split_int hf r _ (main_integrable hf M.U hM.U_meas hM.U_bdd)

lemma main_atom_null (hM : M.Standing) (hf : M.InDeltaMu0 f) (r : ℝ)
    (h0 : f ({p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D) = 0) : slackLeft M f r = M.slack f r := by
  obtain ⟨h1, h2⟩ := main_split hM hf r
  have hz : f.restrict ({p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D) = 0 := Measure.restrict_eq_zero.2 h0
  have hx : contBeliefGe f r = contBelief f r := by
    funext θ; rw [h1 θ, hz]; simp
  unfold slackLeft slack
  rw [hx, h2, hz]; simp

/-- The jump estimate on `[r, r + ε)` for a perturbation of an atom at `r`. -/
lemma main_jump (hM : M.Standing) {A : Set ((Θ → ℝ) × ℝ)} {a b ε r : ℝ}
    (h : PertOK M f A a b ε) (hAr : ∀ p ∈ A, p.2 = r) {t : ℝ} (ht : t ∈ M.T) (hrt : r ≤ t)
    (htr : t < r + ε) :
    M.slack f t + b * ((∫ p in A, M.U p.1 (p.2 + ε) ∂f) -
        M.Uhom (contBelief f t + fun θ => ∫ p in A, p.1 θ ∂f) t + M.Uhom (contBelief f t) t) ≤
      M.slack (perturb f A a b ε) t := by
  set y : Θ → ℝ := fun θ => ∫ p in A, p.1 θ ∂f with hy
  have hb1 : b ≤ 1 := by linarith [h.hab, h.ha]
  have hx' : contBelief (perturb f A a b ε) t = contBelief f t + b • y := by
    funext θ
    rw [contBelief_perturb M f A a b ε hM h t θ]
    rw [setIntegral_congr_fun h.hA (g := fun p => b * p.1 θ) (fun p hp => by
      have e := hAr p hp
      simp only
      rw [if_neg (by rw [e]; linarith [h.hε]), if_pos (by rw [e]; exact htr),
        if_neg (by rw [e]; linarith)]
      ring), integral_const_mul]
    simp [hy, smul_eq_mul]
  have hv : M.contValue (perturb f A a b ε) t = M.contValue f t +
      b * ∫ p in A, M.U p.1 (p.2 + ε) ∂f := by
    rw [contValue_perturb M f A a b ε hM h t]
    rw [setIntegral_congr_fun h.hA (g := fun p => b * M.U p.1 (p.2 + ε)) (fun p hp => by
      have e := hAr p hp
      simp only
      rw [if_neg (by rw [e]; linarith [h.hε]), if_pos (by rw [e]; exact htr),
        if_neg (by rw [e]; linarith)]
      ring), integral_const_mul]
  have hxnn := (contBelief_nonneg M f h.hf t).1
  have hynn : ∀ θ, 0 ≤ y θ := fun θ =>
    setIntegral_nonneg h.hA (fun p hp => (h.hAD hp).1.1 θ)
  have hconv := (uhom_convexOn M hM t ht).2 (x := contBelief f t) (y := contBelief f t + y)
    hxnn (fun θ => add_nonneg (hxnn θ) (hynn θ)) (by linarith : (0:ℝ) ≤ 1 - b) h.hb
    (by ring : (1 - b) + b = 1)
  have he : (1 - b) • contBelief f t + b • (contBelief f t + y) = contBelief f t + b • y := by
    funext θ; simp [smul_eq_mul]; ring
  rw [he] at hconv
  simp only [smul_eq_mul] at hconv
  unfold slack
  rw [hx', hv]
  nlinarith

end Atom

section Bracket
variable {Θ : Type} [Fintype Θ] {M : Model Θ} {f : Measure ((Θ → ℝ) × ℝ)}

lemma main_bracket (hM : M.Standing) (h2 : M.Assumption2) (hf : M.InDeltaMu0 f) {r : ℝ}
    (hr0 : 0 ≤ r) (hrT : r < M.Tbar) (hJ : 0 < slackLeft M f r - M.slack f r) :
    ∃ ε0 > 0, ε0 ≤ M.Tbar - r ∧ ∀ ε, 0 < ε → ε ≤ ε0 → ∀ t ∈ Icc r M.Tbar, t < r + ε →
      0 < (∫ p in {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D, M.U p.1 (p.2 + ε) ∂f) -
        M.Uhom (contBelief f t + fun θ => ∫ p in {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D, p.1 θ ∂f) t +
        M.Uhom (contBelief f t) t := by
  set A := {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D with hAdef
  set y : Θ → ℝ := fun θ => ∫ p in A, p.1 θ ∂f with hy
  set J := slackLeft M f r - M.slack f r with hJdef
  have hA : MeasurableSet A := main_atom_meas M r
  obtain ⟨hs1, hs2⟩ := main_split hM hf r
  have hxGe : contBeliefGe f r = contBelief f r + y := by funext θ; rw [hs1 θ]; rfl
  set W0 := ∫ p in A, M.U p.1 p.2 ∂f with hW0
  have hJeq : J = W0 - M.Uhom (contBelief f r + y) r + M.Uhom (contBelief f r) r := by
    rw [hJdef]; unfold slackLeft slack; rw [hxGe, hs2]; ring
  have hynn : ∀ θ, 0 ≤ y θ := fun θ => setIntegral_nonneg hA (fun p hp => hp.2.1.1 θ)
  -- continuity of the Uhom part
  set Φ : (Θ → ℝ) × ℝ → ℝ := fun q => M.Uhom q.1 q.2 with hΦ
  have hΦc := uhom_continuousOn M hM h2
  have hmaps : ∀ z : Θ → ℝ, (∀ θ, 0 ≤ z θ) →
      MapsTo (fun t : ℝ => (contBelief f t + z, t)) (Icc r M.Tbar)
        ({x : Θ → ℝ | ∀ θ, 0 ≤ x θ} ×ˢ M.T) := by
    intro z hz t ht
    exact ⟨fun θ => add_nonneg ((contBelief_nonneg M f hf t).1 θ) (hz θ),
      ⟨by linarith [ht.1], ht.2⟩⟩
  have hgc : ∀ z : Θ → ℝ, ContinuousWithinAt (fun t : ℝ => (contBelief f t + z, t)) (Icc r M.Tbar) r :=
    fun z => (((contBelief_rightCont M f hf r).mono Icc_subset_Ici_self).add
      continuousWithinAt_const).prodMk continuousWithinAt_id
  have hrmem : r ∈ Icc r M.Tbar := ⟨le_rfl, hrT.le⟩
  have hc1 : ContinuousWithinAt (Φ ∘ fun t : ℝ => (contBelief f t + y, t)) (Icc r M.Tbar) r :=
    ContinuousWithinAt.comp (f := fun t : ℝ => (contBelief f t + y, t)) (x := r)
      (hΦc _ (hmaps y hynn hrmem)) (hgc y) (hmaps y hynn)
  have hc0 : ContinuousWithinAt (Φ ∘ fun t : ℝ => (contBelief f t + 0, t)) (Icc r M.Tbar) r :=
    ContinuousWithinAt.comp (f := fun t : ℝ => (contBelief f t + 0, t)) (x := r)
      (hΦc _ (hmaps 0 (fun _ => le_rfl) hrmem)) (hgc 0) (hmaps 0 (fun _ => le_rfl))
  have hF := hc1.neg.add hc0
  obtain ⟨δ1, hδ1, hF'⟩ := Metric.continuousWithinAt_iff.1 hF (J / 3) (by linarith)
  -- uniform continuity of U on D
  have hDc : IsCompact M.D := (isCompact_stdSimplex ℝ Θ).prod isCompact_Icc
  have hUu := hDc.uniformContinuousOn_of_continuous h2.1
  obtain ⟨δ2, hδ2, hU'⟩ := Metric.uniformContinuousOn_iff.1 hUu (J / 3) (by linarith)
  refine ⟨min (min (δ1 / 2) (δ2 / 2)) (M.Tbar - r), lt_min (lt_min (by linarith) (by linarith))
    (by linarith), min_le_right _ _, ?_⟩
  intro ε hε hεle t ht htr
  have hε1 : ε ≤ δ1 / 2 := hεle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε2 : ε ≤ δ2 / 2 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε3 : ε ≤ M.Tbar - r := hεle.trans (min_le_right _ _)
  -- the W part
  have hsD : ∀ p ∈ A, (p.1, p.2 + ε) ∈ M.D := fun p hp =>
    ⟨hp.2.1, show 0 ≤ p.2 + ε by rw [hp.1]; linarith, show p.2 + ε ≤ M.Tbar by rw [hp.1]; linarith⟩
  have iUp := main_intOn hf hA _ (main_mshift ε) hsD M.U hM.U_meas hM.U_bdd
  have iU0 := main_intOn hf hA id measurable_id (fun p hp => hp.2) M.U hM.U_meas hM.U_bdd
  simp only [id] at iU0
  have hW : |(∫ p in A, M.U p.1 (p.2 + ε) ∂f) - W0| ≤ J / 3 := by
    rw [hW0, ← integral_sub iUp iU0]
    have hfin : f A < ∞ := by haveI := hf.1; exact measure_lt_top f A
    have := norm_setIntegral_le_of_norm_le_const (μ := f) (C := J / 3) hfin
      (f := fun p => M.U p.1 (p.2 + ε) - M.U p.1 p.2) (fun p hp => by
        have hd : dist (p.1, p.2 + ε) p < δ2 := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq]
          simp only [add_sub_cancel_left, abs_of_pos hε]
          rw [max_eq_right hε.le]; linarith
        have := hU' _ (hsD p hp) _ hp.2 hd
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le)
    rw [Real.norm_eq_abs] at this
    calc _ ≤ J / 3 * f.real A := this
      _ ≤ J / 3 * 1 := by gcongr; exact main_real_le_one M hf A
      _ = J / 3 := by ring
  have hdist : dist t r < δ1 := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.1])]; linarith
  have hFt := hF' ht hdist
  rw [Real.dist_eq] at hFt
  simp only [hΦ, Function.comp, add_zero, Pi.add_apply, Pi.neg_apply] at hFt
  have h1 := (abs_lt.1 hFt).1
  have h2' := (abs_le.1 hW).1
  rw [hJeq] at h1 h2'
  linarith

end Bracket

/-- Primal form of Theorem 3: any solution of (R) under time-risk loving preferences with
`t̄ < Tbar` makes (OC-C) bind on `[0, t̄]`. -/
theorem theorem_3_primal {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (f : Measure ((Θ → ℝ) × ℝ)) (hf : M.SolvesR f)
    (htbar : Model.supTime f < M.Tbar) :
    ∀ t, 0 ≤ t → t ≤ Model.supTime f → M.slack f t = 0 := by
  intro t ht0 htt
  have hf1 := hf.1.1
  obtain ⟨hsT, hsnull, hs0⟩ := supTime_props M hM f hf1
  set tb := Model.supTime f with htb
  by_contra hne
  have htint : ∀ u, 0 ≤ u → u ≤ tb → u ∈ M.Tint := fun u h0 h1 => ⟨h0, by linarith⟩
  have hpos : 0 < M.slack f t := lt_of_le_of_ne (hf.1.2 t (htint t ht0 htt)) (Ne.symm hne)
  set S := {u : ℝ | t ≤ u ∧ M.slack f u = 0} with hS
  have hSne : S.Nonempty := ⟨tb, htt, hs0⟩
  have hSbdd : BddBelow S := ⟨t, fun u hu => hu.1⟩
  set r := sInf S with hr
  have hrt : t ≤ r := le_csInf hSne (fun u hu => hu.1)
  have hrtb : r ≤ tb := csInf_le hSbdd ⟨htt, hs0⟩
  have hposr : ∀ u, t ≤ u → u < r → 0 < M.slack f u := by
    intro u h1 h2'
    have hnot : u ∉ S := fun hu => absurd (csInf_le hSbdd hu) (not_le.2 h2')
    have hge := hf.1.2 u (htint u (by linarith) (by linarith))
    rcases hge.lt_or_eq with h | h
    · exact h
    · exact absurd ⟨h1, h.symm⟩ hnot
  have hr0 : M.slack f r = 0 := by
    by_contra hne'
    have hgr : 0 < M.slack f r :=
      lt_of_le_of_ne (hf.1.2 r (htint r (by linarith) hrtb)) (Ne.symm hne')
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1
      (slack_rightCont M hM h2 f hf1 r (htint r (by linarith) hrtb)) _ hgr
    obtain ⟨u, huS, hu⟩ := exists_lt_of_csInf_lt hSne (by linarith : r < r + δ)
    have hru : r ≤ u := csInf_le hSbdd huS
    have := hδ' (show u ∈ Ici r from hru)
      (by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    rw [Real.dist_eq, huS.2, zero_sub, abs_neg, abs_of_pos hgr] at this
    exact lt_irrefl _ this
  have htr : t < r := lt_of_le_of_ne hrt (fun h => by rw [← h] at hr0; linarith)
  have hrT : r < M.Tbar := lt_of_le_of_lt hrtb htbar
  have hDm := main_measD M
  have hTmem : ∀ u, 0 ≤ u → u ≤ r → u ∈ M.T := fun u h0 h1 => ⟨h0, by linarith⟩
  rcases (zero_le : 0 ≤ f {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo t r}).eq_or_lt with h0 | hposm
  · -- case (b): no mass stops in `(t, r)`, so `G` jumps down at an atom at `r`
    have hmono : ∀ u, t ≤ u → u < r → M.slack f t ≤ M.slack f u := fun u h1 h2' =>
      slack_mono_of_null M hM f hf1 t r h0.symm t u le_rfl h1 h2' (hTmem t ht0 hrt)
        (hTmem u (by linarith) h2'.le)
    have hleft : M.slack f t ≤ slackLeft M f r := by
      have hl := slack_leftLim M hM h2 f hf1 r ⟨by linarith, hrT.le⟩
      apply ge_of_tendsto hl
      filter_upwards [Ioo_mem_nhdsLT htr] with u hu using hmono u hu.1.le hu.2
    have hJ : 0 < slackLeft M f r - M.slack f r := by rw [hr0]; linarith
    set A := {p : (Θ → ℝ) × ℝ | p.2 = r} ∩ M.D with hAdef
    have hA0 : 0 < f A := by
      rcases (zero_le : 0 ≤ f A).eq_or_lt with h | h
      · have := main_atom_null hM hf1 r h.symm
        rw [this] at hJ; simp at hJ
      · exact h
    obtain ⟨ε0, hε0, hε0T, hbr⟩ := main_bracket hM h2 hf1 (by linarith : 0 ≤ r) hrT hJ
    obtain ⟨s, hs, hsm⟩ := main_small hM h2 (f := f) hpos
    set ε := min ε0 ((r - t) / 2) with hεdef
    have hε : 0 < ε := lt_min hε0 (by linarith)
    have hε1 : ε ≤ ε0 := min_le_left _ _
    have hε2 : ε ≤ (r - t) / 2 := min_le_right _ _
    apply main_improve hM U1 U2 V1 V2 hU hV hcurv hf (main_atom_meas M r) inter_subset_right
      (lo := r) (hi := r) (fun p hp => ⟨(hp.1 : p.2 = r).ge, (hp.1 : p.2 = r).le⟩) hε
      (fun p hp => ⟨by rw [(hp.1 : p.2 = r)]; linarith, by rw [(hp.1 : p.2 = r)]; linarith⟩) hA0
    refine ⟨s, hs, fun a b ha hab hs' h1 hok u hu hlo hhi => ?_⟩
    by_cases hur : u < r
    · have h1' := hsm A a b ε hok hs' u (Ico_subset_Icc_self hu)
      have h2' := hmono u (by linarith) hur
      linarith
    · have hj := main_jump hM hok (fun p hp => (hp.1 : p.2 = r)) (Ico_subset_Icc_self hu)
        (not_lt.1 hur) hhi
      have hb := hbr ε hε hε1 u ⟨not_lt.1 hur, hu.2.le⟩ hhi
      have hocc := hf.1.2 u hu
      have hbnn : 0 ≤ b := by linarith
      have := mul_nonneg hbnn hb.le
      linarith
  · -- case (a): positive mass stops inside `(t, r)` where `G > 0`
    obtain ⟨a', b', ha', hab', hb', hm⟩ := main_window hposm
    obtain ⟨η, hη, hηG⟩ := main_pos_min hM h2 hf1 (c := (t + a') / 2) (d := (b' + r) / 2)
      (by linarith) (by linarith) (by linarith)
      (fun u hu => hposr u (by linarith [hu.1]) (by linarith [hu.2]))
    set ε := min ((a' - t) / 2) ((r - b') / 2) with hεdef
    have hε : 0 < ε := lt_min (by linarith) (by linarith)
    have hε1 : ε ≤ (a' - t) / 2 := min_le_left _ _
    have hε2 : ε ≤ (r - b') / 2 := min_le_right _ _
    set A := {p : (Θ → ℝ) × ℝ | p.2 ∈ Ioo a' b'} ∩ M.D with hAdef
    have hA : MeasurableSet A := (measurable_snd measurableSet_Ioo).inter hDm
    have hA0 : 0 < f A := by rw [hAdef, measure_inter_conull hf1.2.1]; exact hm
    obtain ⟨s, hs, hsm⟩ := main_small hM h2 (f := f) hη
    apply main_improve hM U1 U2 V1 V2 hU hV hcurv hf hA inter_subset_right
      (lo := a') (hi := b') (fun p hp => ⟨hp.1.1.le, hp.1.2.le⟩) hε
      (fun p hp => ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩) hA0
    refine ⟨s, hs, fun a b ha hab hs' h1 hok u hu hlo hhi => ?_⟩
    have h1' := hsm A a b ε hok hs' u (Ico_subset_Icc_self hu)
    have h2' := hηG u ⟨by linarith, by linarith⟩
    linarith

end PersuasionStopping.T3


open MeasureTheory Set Filter Topology Real in
open scoped ENNReal in
open PersuasionStopping in
theorem solution {Θ : Type} [Fintype Θ] [DecidableEq Θ] (M : Model Θ) (hM : M.Standing)
    (h1 : M.Assumption1) (h2 : M.Assumption2) (U1 U2 V1 V2 : (Θ → ℝ) → ℝ → ℝ)
    (hU : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.U μ) (U1 μ t) M.T t ∧ HasDerivWithinAt (U1 μ) (U2 μ t) M.T t)
    (hV : ∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T,
      HasDerivWithinAt (M.V μ) (V1 μ t) M.T t ∧ HasDerivWithinAt (V1 μ) (V2 μ t) M.T t)
    (hcurv : (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V2 μ t ∧ 0 ≤ U2 μ t) ∨
      (∀ μ ∈ stdSimplex ℝ Θ, ∀ t ∈ M.T, 0 < V1 μ t ∧ 0 ≤ V2 μ t ∧ 0 < U2 μ t))
    (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (hD : M.SolvesD f Λ)
    (htbar : Model.supTime f < M.Tbar) :
    ∀ t, 0 ≤ t → t ≤ Model.supTime f → M.slack f t = 0 :=
  PersuasionStopping.T3.theorem_3_primal M hM h2 U1 U2 V1 V2 hU hV hcurv f
    (PersuasionStopping.solvesR_of_solvesD M hM f Λ hD) htbar

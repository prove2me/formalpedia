-- Prove2me | solution 1 for RobustRegulation.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:47:13.204502+00:00
-- url     : https://prove2.me/submissions/229786df-b527-4aa3-9edd-e662cfab0186

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core
import Theorems.hex_14.hex_47.Thm_RobustRegulation_lemma_1
import Theorems.hex_41.hex_6c.Thm_RobustRegulation_demand_monotoneOn
import Theorems.hex_38.hex_04.Thm_RobustRegulation_demand_continuousOn
import Theorems.hex_24.hex_69.Thm_RobustRegulation_nature_lower_corner

set_option autoImplicit false

open MeasureTheory Filter Set
open scoped ENNReal Topology

noncomputable section

-- ===== Env =====
namespace RobustRegulation

namespace TypeEnvironment

variable (E : TypeEnvironment)

lemma Θ_eq : E.Θ = Set.Icc E.lower E.upper := rfl

lemma measurableSet_Θ : MeasurableSet E.Θ := measurableSet_Icc

lemma isCompact_Θ : IsCompact E.Θ := isCompact_Icc

lemma isClosed_Θ : IsClosed E.Θ := isClosed_Icc

lemma convex_Θ : Convex ℝ E.Θ := convex_Icc _ _

instance isProb : IsProbabilityMeasure E.F := E.probability

lemma lower_mem : E.lower ∈ E.Θ := ⟨le_rfl, fun i => (E.nondegenerate i).le⟩

lemma upper_mem : E.upper ∈ E.Θ := ⟨fun i => (E.nondegenerate i).le, le_rfl⟩

lemma F_compl : E.F E.Θᶜ = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)]
  convert measure_empty (μ := (volume : Measure (TypeVector E.d)))
  ext x
  simp only [mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_empty_iff_false, iff_false, not_and]
  intro h hx
  exact h (by rw [hfout x hx]; simp)

lemma ae_mem : ∀ᵐ θ ∂E.F, θ ∈ E.Θ := by
  rw [ae_iff]; exact E.F_compl

lemma restrict_Θ : E.F.restrict E.Θ = E.F := Measure.restrict_eq_self_of_ae_mem E.ae_mem

lemma F_ac : E.F ≪ volume := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF]; exact withDensity_absolutelyContinuous _ _

lemma vol_null_of_F_null (S : Set (TypeVector E.d)) (h : E.F S = 0) :
    volume (E.Θ ∩ S) = 0 := by
  obtain ⟨f, hfm, hf0, hfpos, hfout, hF⟩ := E.positive_density
  rw [hF, withDensity_apply_eq_zero' (hfm.ennreal_ofReal.aemeasurable)] at h
  refine measure_mono_null ?_ h
  intro x ⟨hx, hS⟩
  refine ⟨?_, hS⟩
  simp only [mem_setOf_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact hfpos x hx

lemma face_null (i : Fin E.d) (a : ℝ) : E.F {θ | θ i = a} = 0 := by
  apply E.F_ac
  classical
  have hsub : {θ : TypeVector E.d | θ i = a} ⊆
      Set.univ.pi (fun j => if j = i then ({a} : Set ℝ) else Set.univ) := by
    intro θ hθ j _
    by_cases hj : j = i
    · subst hj; simpa using hθ
    · simp [hj]
  refine measure_mono_null hsub ?_
  rw [volume_pi_pi]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp

end TypeEnvironment

/-! ## Basic integrability helpers -/

lemma TypeEnvironment.integrable_of_bdd (E : TypeEnvironment) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable φ E.F :=
  Integrable.of_bound hφ K (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

lemma TypeEnvironment.integrable_mean_mul (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    Integrable (fun θ => (m θ : ℝ) * φ θ) E.F :=
  hm.2.1.mul_bdd hφ (E.ae_mem.mono fun θ hθ => by simpa using hK θ hθ)

/-- Covariance with a test function splits as `∫ m φ - μ ∫ φ`. -/
lemma TypeEnvironment.cov_eq (E : TypeEnvironment) {μ : ℝ} {m : ConditionalMean E}
    (hm : InMZero E μ m) {φ : TypeVector E.d → ℝ}
    (hφ : AEStronglyMeasurable φ E.F) (K : ℝ) (hK : ∀ θ ∈ E.Θ, |φ θ| ≤ K) :
    SelectionCovariance E μ m φ = ∫ θ, (m θ : ℝ) * φ θ ∂E.F - μ * ∫ θ, φ θ ∂E.F := by
  unfold SelectionCovariance
  simp_rw [sub_mul]
  rw [integral_sub (E.integrable_mean_mul hm hφ K hK) ((E.integrable_of_bdd hφ K hK).const_mul μ),
    integral_const_mul]

/-! ## Contraction maps toward a point of the rectangle -/

def contr {d : ℕ} (a : TypeVector d) (l : ℝ) (y : TypeVector d) : TypeVector d :=
  a + l • (y - a)

lemma contr_continuous {d : ℕ} (a : TypeVector d) (l : ℝ) : Continuous (contr a l) := by
  unfold contr; fun_prop

lemma contr_measurable {d : ℕ} (a : TypeVector d) (l : ℝ) : Measurable (contr a l) :=
  (contr_continuous a l).measurable

lemma contr_mem (E : TypeEnvironment) {a : TypeVector E.d} (ha : a ∈ E.Θ) {l : ℝ}
    (hl0 : 0 ≤ l) (hl1 : l ≤ 1) {y : TypeVector E.d} (hy : y ∈ E.Θ) :
    contr a l y ∈ E.Θ := by
  have : contr a l y = (1 - l) • a + l • y := by
    unfold contr; module
  rw [this]
  exact E.convex_Θ ha hy (by linarith) hl0 (by ring)

end RobustRegulation

-- ===== Model =====
namespace RobustRegulation

/-! ## Strictly concave functions: strict decrease away from a maximizer -/

lemma strictConcave_lt_right {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConcaveOn ℝ I f)
    {x0 k q : ℝ} (hx0 : x0 ∈ I) (hq : q ∈ I) (hmax : ∀ y ∈ I, f y ≤ f x0)
    (h1 : x0 ≤ k) (h2 : k < q) : f q < f k := by
  have hxq : x0 ≠ q := by intro h; subst h; linarith
  have hfq : f q ≤ f x0 := hmax q hq
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    have hmid : (x0 + q) / 2 ∈ openSegment ℝ x0 q := by
      rw [openSegment_eq_Ioo (by linarith)]; constructor <;> linarith
    have := hf.lt_on_openSegment hx0 hq hxq hmid
    rw [min_eq_right hfq] at this
    have hmI : (x0 + q) / 2 ∈ I := hf.1.openSegment_subset hx0 hq hmid
    linarith [hmax _ hmI]
  · have hk : k ∈ openSegment ℝ x0 q := by
      rw [openSegment_eq_Ioo (by linarith)]; exact ⟨h, h2⟩
    have := hf.lt_on_openSegment hx0 hq hxq hk
    rwa [min_eq_right hfq] at this

lemma strictConcave_lt_left {f : ℝ → ℝ} {I : Set ℝ} (hf : StrictConcaveOn ℝ I f)
    {x0 k q : ℝ} (hx0 : x0 ∈ I) (hq : q ∈ I) (hmax : ∀ y ∈ I, f y ≤ f x0)
    (h1 : k ≤ x0) (h2 : q < k) : f q < f k := by
  have hxq : q ≠ x0 := by intro h; subst h; linarith
  have hfq : f q ≤ f x0 := hmax q hq
  rcases eq_or_lt_of_le h1 with h | h
  · subst h
    have hmid : (q + k) / 2 ∈ openSegment ℝ q k := by
      rw [openSegment_eq_Ioo (by linarith)]; constructor <;> linarith
    have := hf.lt_on_openSegment hq hx0 hxq hmid
    rw [min_eq_left hfq] at this
    have hmI : (q + k) / 2 ∈ I := hf.1.openSegment_subset hq hx0 hmid
    linarith [hmax _ hmI]
  · have hk : k ∈ openSegment ℝ q x0 := by
      rw [openSegment_eq_Ioo (by linarith)]; exact ⟨h2, h⟩
    have := hf.lt_on_openSegment hq hx0 hxq hk
    rwa [min_eq_left hfq] at this

namespace MainModel

variable (M : MainModel)

/-- Net utility `u(q,θ) - p q` at the linear price `p`. -/
def net (p q : ℝ) (θ : TypeVector M.env.d) : ℝ := M.u q θ - p * q

lemma net_strictConcave (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    StrictConcaveOn ℝ (Icc 0 M.A) (fun q => M.net p q θ) := by
  have hcd := M.quantity_twice_contDiff θ hθ
  apply strictConcaveOn_of_deriv2_neg (convex_Icc 0 M.A)
  · exact hcd.continuousOn.sub (continuousOn_const.mul continuousOn_id)
  · intro x hx
    rw [interior_Icc] at hx
    have hev : deriv (fun q => M.net p q θ) =ᶠ[𝓝 x]
        fun y => deriv (fun q => M.u q θ) y - p := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      have hd : DifferentiableAt ℝ (fun q => M.u q θ) y :=
        (hcd.contDiffAt (Icc_mem_nhds hy.1 hy.2)).differentiableAt (by norm_num)
      have hd2 : HasDerivAt (fun q => M.net p q θ) (deriv (fun q => M.u q θ) y - p * 1) y :=
        hd.hasDerivAt.sub ((hasDerivAt_id y).const_mul p)
      rw [hd2.deriv, mul_one]
    show deriv (deriv (fun q => M.net p q θ)) x < 0
    rw [hev.deriv_eq, deriv_sub_const]
    exact M.second_derivative_neg x hx θ hθ

lemma demand_mem (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    M.demand p θ ∈ Icc 0 M.A := M.demand_feasible p θ hθ

lemma net_le_demand (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {q : ℝ}
    (hq : q ∈ Icc 0 M.A) : M.net p q θ ≤ M.net p (M.demand p θ) θ :=
  M.demand_optimal p θ hθ q hq

lemma net_lt_demand (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {q : ℝ}
    (hq : q ∈ Icc 0 M.A) (hne : q ≠ M.demand p θ) :
    M.net p q θ < M.net p (M.demand p θ) θ := by
  refine lt_of_le_of_ne (M.net_le_demand p hθ hq) fun heq => hne ?_
  apply M.demand_unique p θ hθ q hq
  intro r hr
  have := M.net_le_demand p hθ hr
  unfold net at this heq
  linarith

/-- Strict optimality of `max (D p θ) k` on `[k, A]`. -/
lemma net_lt_floor (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc k M.A) (hne : q ≠ max (M.demand p θ) k) :
    M.net p q θ < M.net p (max (M.demand p θ) k) θ := by
  have hD := M.demand_mem p hθ
  have hqI : q ∈ Icc 0 M.A := ⟨hk.1.trans hq.1, hq.2⟩
  rcases le_total k (M.demand p θ) with h | h
  · rw [max_eq_left h] at hne ⊢
    exact M.net_lt_demand p hθ hqI hne
  · rw [max_eq_right h] at hne ⊢
    have hlt : k < q := lt_of_le_of_ne hq.1 (Ne.symm hne)
    exact strictConcave_lt_right (f := fun q => M.net p q θ) (M.net_strictConcave p hθ) hD hqI
      (fun y hy => M.net_le_demand p hθ hy) h hlt

lemma net_le_floor (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc k M.A) :
    M.net p q θ ≤ M.net p (max (M.demand p θ) k) θ := by
  by_cases hne : q = max (M.demand p θ) k
  · rw [hne]
  · exact (M.net_lt_floor p hθ hk hq hne).le

/-- Strict optimality of `min (D p θ) k` on `[0, k]`. -/
lemma net_lt_ceiling (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc 0 k) (hne : q ≠ min (M.demand p θ) k) :
    M.net p q θ < M.net p (min (M.demand p θ) k) θ := by
  have hD := M.demand_mem p hθ
  have hqI : q ∈ Icc 0 M.A := ⟨hq.1, hq.2.trans hk.2⟩
  rcases le_total (M.demand p θ) k with h | h
  · rw [min_eq_left h] at hne ⊢
    exact M.net_lt_demand p hθ hqI hne
  · rw [min_eq_right h] at hne ⊢
    have hlt : q < k := lt_of_le_of_ne hq.2 hne
    exact strictConcave_lt_left (f := fun q => M.net p q θ) (M.net_strictConcave p hθ) hD hqI
      (fun y hy => M.net_le_demand p hθ hy) h hlt

lemma net_le_ceiling (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) {k : ℝ}
    (hk : k ∈ Icc 0 M.A) {q : ℝ} (hq : q ∈ Icc 0 k) :
    M.net p q θ ≤ M.net p (min (M.demand p θ) k) θ := by
  by_cases hne : q = min (M.demand p θ) k
  · rw [hne]
  · exact (M.net_lt_ceiling p hθ hk hq hne).le

/-! ## Monotonicity (Topkis) -/

lemma ic_monotoneOn {q : FullAllocation M} {t : FullPayment M}
    (hIC : IncentiveCompatible M q t) (ξ : NNReal) :
    MonotoneOn (fun θ => q θ ξ) M.env.Θ := by
  intro θL hL θH hH hle
  by_contra hlt
  push_neg at hlt
  have hne : θL ≠ θH := by rintro rfl; exact lt_irrefl _ hlt
  have hfL := hIC.1 θL hL ξ
  have hfH := hIC.1 θH hH ξ
  have hid := M.strict_increasing_differences (q θH ξ) (q θL ξ) hfH.1 hlt hfL.2
    θL hL θH hH hle hne
  have h1 := hIC.2 θL hL ξ θH hH ξ
  have h2 := hIC.2 θH hH ξ θL hL ξ
  linarith

end MainModel

end RobustRegulation

-- ===== DemandUse =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

lemma demand_monotoneOn (p : ℝ) : MonotoneOn (M.demand p) M.env.Θ :=
  RobustRegulation.demand_monotoneOn M p

lemma demand_continuousOn (p : ℝ) : ContinuousOn (M.demand p) M.env.Θ :=
  RobustRegulation.demand_continuousOn M p

end MainModel

end RobustRegulation

-- ===== Welfare =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

lemma aemeasurable_of_continuousOn {f : TypeVector M.env.d → ℝ}
    (hf : ContinuousOn f M.env.Θ) : AEMeasurable f M.env.F := by
  rw [← M.env.restrict_Θ]; exact hf.aemeasurable M.env.measurableSet_Θ

/-- `θ ↦ u(q θ, θ)` is integrable for any a.e.-measurable feasible allocation. -/
lemma integrable_u_comp {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    Integrable (fun θ => M.u (q θ) θ) M.env.F := by
  classical
  set K : Set (ℝ × TypeVector M.env.d) := Icc 0 M.A ×ˢ M.env.Θ with hK
  have hKc : IsCompact K := isCompact_Icc.prod M.env.isCompact_Θ
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn M.joint_continuous
  set ψ : ℝ × TypeVector M.env.d → ℝ := K.piecewise (Function.uncurry M.u) 0 with hψ
  have hψm : Measurable ψ :=
    M.joint_continuous.measurable_piecewise continuousOn_const hKc.isClosed.measurableSet
  have hmeas : AEStronglyMeasurable (fun θ => M.u (q θ) θ) M.env.F := by
    refine ⟨fun θ => ψ (hq.mk q θ, θ), ?_, ?_⟩
    · exact (hψm.comp (hq.measurable_mk.prodMk measurable_id)).stronglyMeasurable
    · filter_upwards [hq.ae_eq_mk, M.env.ae_mem] with θ h1 hθ
      rw [← h1, hψ, Set.piecewise_eq_of_mem _ _ _ (show (q θ, θ) ∈ K from ⟨hqm θ hθ, hθ⟩)]
      rfl
  refine Integrable.of_bound hmeas C ?_
  filter_upwards [M.env.ae_mem] with θ hθ
  exact hC (q θ, θ) ⟨hqm θ hθ, hθ⟩

lemma abs_le_A {q : ReducedAllocation M} (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    ∀ θ ∈ M.env.Θ, |q θ| ≤ M.A := fun θ hθ => by
  rw [abs_le]; constructor <;> linarith [(hqm θ hθ).1, (hqm θ hθ).2, M.A_pos]

lemma integrable_q {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) : Integrable q M.env.F :=
  M.env.integrable_of_bdd hq.aestronglyMeasurable M.A (M.abs_le_A hqm)

lemma integrable_net (p : ℝ) {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    Integrable (fun θ => M.net p (q θ) θ) M.env.F :=
  (M.integrable_u_comp hq hqm).sub ((M.integrable_q hq hqm).const_mul p)

lemma integrable_mean_mul_q {μ : ℝ} {m : ConditionalMean M.env} (hm : InMZero M.env μ m)
    {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    Integrable (fun θ => (m θ : ℝ) * q θ) M.env.F :=
  M.env.integrable_mean_mul hm hq.aestronglyMeasurable M.A (M.abs_le_A hqm)

lemma welfare_pos_eq {μ : ℝ} {m : ConditionalMean M.env} (hm : InMZero M.env μ m)
    {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    Welfare M .positive q m =
      (∫ θ, M.net M.c (q θ) θ ∂M.env.F) + ∫ θ, (m θ : ℝ) * q θ ∂M.env.F := by
  unfold Welfare
  rw [← integral_add (M.integrable_net M.c hq hqm) (M.integrable_mean_mul_q hm hq hqm)]
  congr 1; funext θ; unfold net; ring

lemma welfare_neg_eq {μ : ℝ} {m : ConditionalMean M.env} (hm : InMZero M.env μ m)
    {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    Welfare M .negative q m =
      (∫ θ, M.net M.c (q θ) θ ∂M.env.F) - ∫ θ, (m θ : ℝ) * q θ ∂M.env.F := by
  unfold Welfare
  rw [← integral_sub (M.integrable_net M.c hq hqm) (M.integrable_mean_mul_q hm hq hqm)]
  congr 1; funext θ; unfold net; ring

/-- The constant conditional mean `μ`. -/
def constMean (μ : ℝ) : ConditionalMean M.env := fun _ => Real.toNNReal μ

lemma constMean_mem {μ : ℝ} (hμ : 0 ≤ μ) (b : SelectionBenchmark) :
    InSelectionSet M.env μ b (M.constMean μ) := by
  have hc : (fun θ => ((M.constMean μ θ : NNReal) : ℝ)) = fun _ => μ := by
    funext θ; simp [constMean, hμ]
  have h0 : InMZero M.env μ (M.constMean μ) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hc]; exact measurable_const
    · rw [hc]; exact integrable_const μ
    · rw [hc]; simp
  have hcov : ∀ φ, SelectionCovariance M.env μ (M.constMean μ) φ = 0 := by
    intro φ; unfold SelectionCovariance
    simp [constMean, hμ]
  refine ⟨h0, ?_⟩
  cases b with
  | unknown => trivial
  | positive => intro φ _ _ _; rw [hcov]
  | negative => intro φ _ _ _; rw [hcov]

lemma integral_constMean_mul {μ : ℝ} (hμ : 0 ≤ μ) (q : ReducedAllocation M) :
    ∫ θ, ((M.constMean μ θ : NNReal) : ℝ) * q θ ∂M.env.F = μ * ∫ θ, q θ ∂M.env.F := by
  simp [constMean, hμ, integral_const_mul]

/-! ## Implementability -/

/-- An allocation that maximizes net utility at price `p` over a menu `S ⊆ [0,A]` is
implementable (by the payment `p q`). -/
lemma reducedImplementable_of_argmax {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (p : ℝ) (S : Set ℝ) (hSA : S ⊆ Icc 0 M.A) (hqS : ∀ θ ∈ M.env.Θ, q θ ∈ S)
    (hopt : ∀ θ ∈ M.env.Θ, ∀ x ∈ S, M.net p x θ ≤ M.net p (q θ) θ) :
    ReducedImplementable M q := by
  refine ⟨hq, fun θ hθ => hSA (hqS θ hθ), fun θ _ => q θ, ⟨fun θ _ => p * q θ, ?_, ?_⟩, ?_⟩
  · intro θ hθ ξ; exact hSA (hqS θ hθ)
  · intro θ hθ ξ θh hθh ξh
    have := hopt θ hθ (q θh) (hqS θh hθh)
    unfold net at this
    simp only
    linarith
  · exact Filter.Eventually.of_forall fun θ _ ξ => rfl

lemma ReducedImplementable.exists_mono {r : ReducedAllocation M}
    (hr : ReducedImplementable M r) :
    ∃ qh : ReducedAllocation M, MonotoneOn qh M.env.Θ ∧
      (∀ θ ∈ M.env.Θ, qh θ ∈ Icc 0 M.A) ∧ r =ᵐ[M.env.F] qh := by
  obtain ⟨-, -, qf, hqf, hae⟩ := hr
  obtain ⟨qhat, hfeas, hmono, hae2⟩ := RobustRegulation.lemma_1 M qf hqf
  refine ⟨qhat, hmono, hfeas, ?_⟩
  filter_upwards [hae, hae2, M.env.ae_mem] with θ h1 h2 hθ
  rw [← h1 hθ 0, h2 hθ 0]

lemma demand_aemeasurable (p : ℝ) : AEMeasurable (M.demand p) M.env.F :=
  M.aemeasurable_of_continuousOn (M.demand_continuousOn p)

lemma floor_aemeasurable (p k : ℝ) : AEMeasurable (fun θ => max (M.demand p θ) k) M.env.F :=
  M.aemeasurable_of_continuousOn (ContinuousOn.sup (M.demand_continuousOn p) continuousOn_const)

lemma ceiling_aemeasurable (p k : ℝ) : AEMeasurable (fun θ => min (M.demand p θ) k) M.env.F :=
  M.aemeasurable_of_continuousOn (ContinuousOn.inf (M.demand_continuousOn p) continuousOn_const)

lemma floor_mem (p : ℝ) {k : ℝ} (hk : k ∈ Icc 0 M.A) :
    ∀ θ ∈ M.env.Θ, max (M.demand p θ) k ∈ Icc 0 M.A := fun θ hθ =>
  ⟨le_max_of_le_right hk.1, max_le (M.demand_mem p hθ).2 hk.2⟩

lemma ceiling_mem (p : ℝ) {k : ℝ} (hk : k ∈ Icc 0 M.A) :
    ∀ θ ∈ M.env.Θ, min (M.demand p θ) k ∈ Icc 0 M.A := fun θ hθ =>
  ⟨le_min (M.demand_mem p hθ).1 hk.1, min_le_of_right_le hk.2⟩

lemma demand_implementable (p : ℝ) : ReducedImplementable M (M.demand p) :=
  M.reducedImplementable_of_argmax (M.demand_aemeasurable p) p (Icc 0 M.A) subset_rfl
    (fun θ hθ => M.demand_mem p hθ) (fun θ hθ x hx => M.net_le_demand p hθ hx)

lemma floor_implementable (p : ℝ) {k : ℝ} (hk : k ∈ Icc 0 M.A) :
    ReducedImplementable M (fun θ => max (M.demand p θ) k) :=
  M.reducedImplementable_of_argmax (M.floor_aemeasurable p k) p (Icc k M.A)
    (fun x hx => ⟨hk.1.trans hx.1, hx.2⟩)
    (fun θ hθ => ⟨le_max_right _ _, max_le (M.demand_mem p hθ).2 hk.2⟩)
    (fun θ hθ x hx => M.net_le_floor p hθ hk hx)

lemma ceiling_implementable (p : ℝ) {k : ℝ} (hk : k ∈ Icc 0 M.A) :
    ReducedImplementable M (fun θ => min (M.demand p θ) k) :=
  M.reducedImplementable_of_argmax (M.ceiling_aemeasurable p k) p (Icc 0 k)
    (fun x hx => ⟨hx.1, hx.2.trans hk.2⟩)
    (fun θ hθ => ⟨le_min (M.demand_mem p hθ).1 hk.1, min_le_right _ _⟩)
    (fun θ hθ x hx => M.net_le_ceiling p hθ hk hx)

lemma exists_net_bound (p : ℝ) :
    ∃ C, ∀ θ ∈ M.env.Θ, ∀ q ∈ Icc 0 M.A, |M.net p q θ| ≤ C := by
  have hKc : IsCompact (Icc 0 M.A ×ˢ M.env.Θ) := isCompact_Icc.prod M.env.isCompact_Θ
  have hg : ContinuousOn (fun z : ℝ × TypeVector M.env.d => M.u z.1 z.2 - p * z.1)
      (Icc 0 M.A ×ˢ M.env.Θ) :=
    M.joint_continuous.sub (continuousOn_const.mul continuous_fst.continuousOn)
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hg
  exact ⟨C, fun θ hθ q hq => by simpa [net] using hC (q, θ) ⟨hq, hθ⟩⟩

lemma net_continuousOn (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    ContinuousOn (fun q => M.net p q θ) (Icc 0 M.A) :=
  (M.quantity_twice_contDiff θ hθ).continuousOn.sub (continuousOn_const.mul continuousOn_id)

end MainModel

end RobustRegulation

-- ===== Nature =====
namespace RobustRegulation

namespace TypeEnvironment

variable (E : TypeEnvironment)

/-- Essential infimum of an a.e.-bounded function, characterized by its two properties. -/
lemma exists_essInf (r : TypeVector E.d → ℝ) (lo hi : ℝ) (hlo : ∀ᵐ θ ∂E.F, lo ≤ r θ)
    (hhi : ∀ᵐ θ ∂E.F, r θ ≤ hi) :
    ∃ e ∈ Icc lo hi, (∀ᵐ θ ∂E.F, e ≤ r θ) ∧ ∀ κ, e < κ → E.F {θ | r θ < κ} ≠ 0 := by
  set K : Set ℝ := {κ | ∀ᵐ θ ∂E.F, κ ≤ r θ} with hK
  have hloK : lo ∈ K := hlo
  have hbdd : ∀ κ ∈ K, κ ≤ hi := by
    intro κ hκ
    obtain ⟨θ, h1, h2⟩ := ((show ∀ᵐ θ ∂E.F, κ ≤ r θ from hκ).and hhi).exists
    linarith
  have hBdd : BddAbove K := ⟨hi, hbdd⟩
  have hne : K.Nonempty := ⟨lo, hloK⟩
  set e := sSup K with he
  have heK : ∀ᵐ θ ∂E.F, e ≤ r θ := by
    have hn : ∀ n : ℕ, ∀ᵐ θ ∂E.F, e - 1 / ((n : ℝ) + 1) ≤ r θ := by
      intro n
      obtain ⟨κ, hκK, hκ⟩ := exists_lt_of_lt_csSup hne
        (show e - 1 / ((n : ℝ) + 1) < e by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith)
      filter_upwards [show ∀ᵐ θ ∂E.F, κ ≤ r θ from hκK] with θ hθ
      linarith
    rw [← ae_all_iff] at hn
    filter_upwards [hn] with θ hθ
    by_contra hlt
    push_neg at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    have := hθ n
    linarith
  refine ⟨e, ⟨le_csSup hBdd hloK, csSup_le hne hbdd⟩, heK, ?_⟩
  intro κ hκ h0
  have : κ ∈ K := by
    show ∀ᵐ θ ∂E.F, κ ≤ r θ
    rw [ae_iff]
    simpa [not_le] using h0
  exact absurd (le_csSup hBdd this) (not_le.mpr hκ)

/-- Essential supremum, dual form. -/
lemma exists_essSup (r : TypeVector E.d → ℝ) (lo hi : ℝ) (hlo : ∀ᵐ θ ∂E.F, lo ≤ r θ)
    (hhi : ∀ᵐ θ ∂E.F, r θ ≤ hi) :
    ∃ e ∈ Icc lo hi, (∀ᵐ θ ∂E.F, r θ ≤ e) ∧ ∀ κ, κ < e → E.F {θ | κ < r θ} ≠ 0 := by
  obtain ⟨e, he, hae, hκ⟩ := E.exists_essInf (fun θ => - r θ) (-hi) (-lo)
    (hhi.mono fun θ h => by linarith) (hlo.mono fun θ h => by linarith)
  refine ⟨-e, ⟨by linarith [he.2], by linarith [he.1]⟩, hae.mono fun θ h => by linarith, ?_⟩
  intro κ hlt
  have := hκ (-κ) (by linarith)
  convert this using 2
  ext θ; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith

/-- Faces of the rectangle are null. -/
lemma lowerFaces_null : E.F (⋃ i, {θ : TypeVector E.d | θ i = E.lower i}) = 0 :=
  measure_iUnion_null fun i => E.face_null i _

lemma upperFaces_null : E.F (⋃ i, {θ : TypeVector E.d | θ i = E.upper i}) = 0 :=
  measure_iUnion_null fun i => E.face_null i _

/-- A small contraction ratio sending the whole rectangle below an interior point. -/
lemma exists_ratio_lower {z : TypeVector E.d} (hz : ∀ i, E.lower i < z i) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ i, l * (E.upper i - E.lower i) ≤ z i - E.lower i := by
  have h : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < 1 ∧ ∀ i, l * (E.upper i - E.lower i) < z i - E.lower i := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine (gt_mem_nhds zero_lt_one).and ?_
    rw [Filter.eventually_all]
    intro i
    have ht : Tendsto (fun l : ℝ => l * (E.upper i - E.lower i)) (𝓝 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (E.upper i - E.lower i)
      rwa [zero_mul] at this
    exact ht.eventually (gt_mem_nhds (sub_pos.mpr (hz i)))
  obtain ⟨l, ⟨hl1, hl2⟩, hl0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨l, hl0, hl1.le, fun i => (hl2 i).le⟩

lemma exists_ratio_upper {z : TypeVector E.d} (hz : ∀ i, z i < E.upper i) :
    ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ i, l * (E.upper i - E.lower i) ≤ E.upper i - z i := by
  have h : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < 1 ∧ ∀ i, l * (E.upper i - E.lower i) < E.upper i - z i := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine (gt_mem_nhds zero_lt_one).and ?_
    rw [Filter.eventually_all]
    intro i
    have ht : Tendsto (fun l : ℝ => l * (E.upper i - E.lower i)) (𝓝 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const (E.upper i - E.lower i)
      rwa [zero_mul] at this
    exact ht.eventually (gt_mem_nhds (sub_pos.mpr (hz i)))
  obtain ⟨l, ⟨hl1, hl2⟩, hl0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨l, hl0, hl1.le, fun i => (hl2 i).le⟩

end TypeEnvironment

end RobustRegulation

-- ===== NatureLower =====
namespace RobustRegulation

namespace TypeEnvironment

variable (E : TypeEnvironment)

/-- **Nature concentrates on low types.** If a function `r` agrees a.e. with a function `qh`
nondecreasing and bounded on the rectangle, and `r < κ` on a set of positive measure, then some
negatively selected conditional mean `m` (a contraction toward the lower corner) has
`∫ m r ≤ μ κ`. -/
lemma exists_mean_lower {μ : ℝ} (hμ : 0 ≤ μ) {r qh : TypeVector E.d → ℝ}
    (hr : AEMeasurable r E.F) (hae : r =ᵐ[E.F] qh) (hmono : MonotoneOn qh E.Θ)
    (B : ℝ) (hB : ∀ θ ∈ E.Θ, |qh θ| ≤ B) {κ : ℝ} (hκ : E.F {θ | r θ < κ} ≠ 0) :
    ∃ m, InSelectionSet E μ .negative m ∧ ∫ θ, (m θ : ℝ) * r θ ∂E.F ≤ μ * κ := by
  -- an interior point below the level `κ`
  set N : Set (TypeVector E.d) := (⋃ i, {θ : TypeVector E.d | θ i = E.lower i}) ∪
    {θ | r θ ≠ qh θ} ∪ E.Θᶜ with hN
  have hN0 : E.F N = 0 :=
    measure_union_null (measure_union_null E.lowerFaces_null (ae_iff.mp hae)) E.F_compl
  have hpos : E.F ({θ | r θ < κ} \ N) ≠ 0 := by
    rwa [measure_diff_null hN0]
  obtain ⟨z, hzS, hzN⟩ := nonempty_of_measure_ne_zero hpos
  simp only [hN, mem_union, mem_iUnion, mem_setOf_eq, mem_compl_iff, not_or, not_exists,
    not_not] at hzN
  obtain ⟨⟨hzface, hzeq⟩, hzΘ⟩ := hzN
  have hzlt : ∀ i, E.lower i < z i := fun i => lt_of_le_of_ne (hzΘ.1 i) (Ne.symm (hzface i))
  obtain ⟨l, hl0, hl1, hl⟩ := E.exists_ratio_lower hzlt
  have hqhm : AEStronglyMeasurable qh E.F := hr.aestronglyMeasurable.congr hae
  obtain ⟨m, hmsel, hmint⟩ := RobustRegulation.nature_lower_corner E μ hμ l hl0 hl1
  refine ⟨m, hmsel, ?_⟩
  have hint : ∫ θ, (m θ : ℝ) * r θ ∂E.F = ∫ θ, (m θ : ℝ) * qh θ ∂E.F :=
    integral_congr_ae (hae.mono fun θ h => by simp only [h])
  obtain ⟨hcm, hmq⟩ := hmint qh hqhm
  rw [hint, hmq]
  apply mul_le_mul_of_nonneg_left _ hμ
  have hle : ∀ θ ∈ E.Θ, qh (E.lower + l • (θ - E.lower)) ≤ κ := by
    intro θ hθ
    have hTz : E.lower + l • (θ - E.lower) ≤ z := by
      intro i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have h1 := hθ.2 i
      have h2 := hl i
      nlinarith
    have := hmono (contr_mem E E.lower_mem hl0.le hl1 hθ) hzΘ hTz
    rw [← hzeq] at this
    exact this.trans (le_of_lt hzS)
  calc ∫ θ, qh (E.lower + l • (θ - E.lower)) ∂E.F ≤ ∫ _θ, κ ∂E.F := by
        refine integral_mono_ae (E.integrable_of_bdd hcm B
          (fun θ hθ => hB _ (contr_mem E E.lower_mem hl0.le hl1 hθ)))
          (integrable_const κ) ?_
        filter_upwards [E.ae_mem] with θ hθ using hle θ hθ
    _ = κ := by simp

end TypeEnvironment

end RobustRegulation

-- ===== Floor =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

/-! ## The floor problem -/

/-- Allocative surplus of the floor allocation `max (D(c,θ)) k`. -/
def floorH (k : ℝ) : ℝ := ∫ θ, M.net M.c (max (M.demand M.c θ) k) θ ∂M.env.F

/-- Outer objective of the floor problem: `H(k) + μ k`. -/
def floorG (μ k : ℝ) : ℝ := M.floorH k + μ * k

lemma floorH_continuousOn : ContinuousOn M.floorH (Icc 0 M.A) := by
  obtain ⟨C, hC⟩ := M.exists_net_bound M.c
  unfold floorH
  apply continuousOn_of_dominated (bound := fun _ => C)
  · intro k hk
    exact (M.integrable_net M.c (M.floor_aemeasurable M.c k)
      (M.floor_mem M.c hk)).aestronglyMeasurable
  · intro k hk
    filter_upwards [M.env.ae_mem] with θ hθ
    rw [Real.norm_eq_abs]
    exact hC θ hθ _ (M.floor_mem M.c hk θ hθ)
  · exact integrable_const C
  · filter_upwards [M.env.ae_mem] with θ hθ
    exact (M.net_continuousOn M.c hθ).comp (continuous_const.max continuous_id).continuousOn
      (fun k hk => M.floor_mem M.c hk θ hθ)

lemma floorG_continuousOn (μ : ℝ) : ContinuousOn (M.floorG μ) (Icc 0 M.A) :=
  M.floorH_continuousOn.add (continuousOn_const.mul continuousOn_id)

lemma exists_floor_max (μ : ℝ) : ∃ k ∈ Icc 0 M.A, IsMaxOn (M.floorG μ) (Icc 0 M.A) k :=
  isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, M.A_pos.le⟩ (M.floorG_continuousOn μ)

lemma floorH_eq_of_ae {k1 k2 : ℝ} (h12 : k1 ≤ k2)
    (h : ∀ᵐ θ ∂M.env.F, k2 ≤ M.demand M.c θ) : M.floorH k1 = M.floorH k2 :=
  integral_congr_ae (h.mono fun θ hθ => by
    simp only [max_eq_left hθ, max_eq_left (h12.trans hθ)])

lemma floorG_mid (μ : ℝ) {k1 k2 : ℝ} (hk1 : k1 ∈ Icc 0 M.A) (hk2 : k2 ∈ Icc 0 M.A)
    (hlt : k1 < k2) (hpos : M.env.F {θ | M.demand M.c θ < k2} ≠ 0) :
    (M.floorG μ k1 + M.floorG μ k2) / 2 < M.floorG μ ((k1 + k2) / 2) := by
  set km := (k1 + k2) / 2 with hkm_def
  have hkm : km ∈ Icc 0 M.A := ⟨by linarith [hk1.1], by linarith [hk2.2]⟩
  set f1 : TypeVector M.env.d → ℝ := fun θ => M.net M.c (max (M.demand M.c θ) k1) θ
  set f2 : TypeVector M.env.d → ℝ := fun θ => M.net M.c (max (M.demand M.c θ) k2) θ
  set fm : TypeVector M.env.d → ℝ := fun θ => M.net M.c (max (M.demand M.c θ) km) θ
  have i1 : Integrable f1 M.env.F :=
    M.integrable_net M.c (M.floor_aemeasurable M.c k1) (M.floor_mem M.c hk1)
  have i2 : Integrable f2 M.env.F :=
    M.integrable_net M.c (M.floor_aemeasurable M.c k2) (M.floor_mem M.c hk2)
  have im : Integrable fm M.env.F :=
    M.integrable_net M.c (M.floor_aemeasurable M.c km) (M.floor_mem M.c hkm)
  set diff : TypeVector M.env.d → ℝ := fun θ => fm θ - (f1 θ + f2 θ) / 2 with hdiff_def
  have hpt : ∀ θ ∈ M.env.Θ, 0 ≤ diff θ ∧ (M.demand M.c θ < k2 → 0 < diff θ) := by
    intro θ hθ
    set x1 := max (M.demand M.c θ) k1
    set x2 := max (M.demand M.c θ) k2
    have hx1 := M.floor_mem M.c hk1 θ hθ
    have hx2 := M.floor_mem M.c hk2 θ hθ
    have havg : (x1 + x2) / 2 ∈ Icc km M.A :=
      ⟨by have := le_max_right (M.demand M.c θ) k1; have := le_max_right (M.demand M.c θ) k2
          rw [hkm_def]; linarith,
       by linarith [hx1.2, hx2.2]⟩
    have hle := M.net_le_floor M.c hθ hkm havg
    have hconc := M.net_strictConcave M.c hθ
    have hstrict : x1 ≠ x2 → (M.net M.c x1 θ + M.net M.c x2 θ) / 2 <
        M.net M.c ((x1 + x2) / 2) θ := by
      intro hne
      have := hconc.2 hx1 hx2 hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num)
      simp only [smul_eq_mul] at this
      rw [show (x1 + x2) / 2 = 1 / 2 * x1 + 1 / 2 * x2 by ring]
      linarith
    have hweak : (M.net M.c x1 θ + M.net M.c x2 θ) / 2 ≤ M.net M.c ((x1 + x2) / 2) θ := by
      by_cases hne : x1 = x2
      · rw [hne, show (x2 + x2) / 2 = x2 by ring]; linarith
      · exact (hstrict hne).le
    refine ⟨by simp only [hdiff_def, fm, f1, f2]; linarith, fun hD => ?_⟩
    have hx2eq : x2 = k2 := max_eq_right hD.le
    have hx1lt : x1 < k2 := max_lt hD hlt
    have := hstrict (by rw [hx2eq]; exact hx1lt.ne)
    simp only [hdiff_def, fm, f1, f2]; linarith
  have hdi : Integrable diff M.env.F := im.sub ((i1.add i2).div_const 2)
  have hint_pos : 0 < ∫ θ, diff θ ∂M.env.F := by
    rw [integral_pos_iff_support_of_nonneg_ae
      (M.env.ae_mem.mono fun θ hθ => (hpt θ hθ).1) hdi]
    refine lt_of_lt_of_le (pos_iff_ne_zero.mpr hpos) (measure_mono_ae ?_)
    filter_upwards [M.env.ae_mem] with θ hθ hD
    exact ((hpt θ hθ).2 hD).ne'
  have i12 : Integrable (fun θ => (f1 θ + f2 θ) / 2) M.env.F := (i1.add i2).div_const 2
  have hint : ∫ θ, diff θ ∂M.env.F = M.floorH km - (M.floorH k1 + M.floorH k2) / 2 := by
    show ∫ θ, (fm θ - (f1 θ + f2 θ) / 2) ∂M.env.F = _
    rw [integral_sub im i12, integral_div, integral_add i1 i2]
    rfl
  unfold floorG
  rw [hkm_def] at hint ⊢
  linarith

lemma floor_max_unique_aux {μ : ℝ} (hμ : 0 < μ) {k1 k2 : ℝ} (hk1 : k1 ∈ Icc 0 M.A)
    (hk2 : k2 ∈ Icc 0 M.A) (hlt : k1 < k2) (h1 : IsMaxOn (M.floorG μ) (Icc 0 M.A) k1)
    (h2 : IsMaxOn (M.floorG μ) (Icc 0 M.A) k2) : False := by
  have g12 : M.floorG μ k2 ≤ M.floorG μ k1 := h1 hk2
  have g21 : M.floorG μ k1 ≤ M.floorG μ k2 := h2 hk1
  by_cases hpos : M.env.F {θ | M.demand M.c θ < k2} = 0
  · have hae : ∀ᵐ θ ∂M.env.F, k2 ≤ M.demand M.c θ := by
      rw [ae_iff]; simpa [not_le] using hpos
    have := M.floorH_eq_of_ae hlt.le hae
    unfold floorG at g12
    rw [this] at g12
    nlinarith
  · have hmid := M.floorG_mid μ hk1 hk2 hlt hpos
    have hkm : (k1 + k2) / 2 ∈ Icc 0 M.A := ⟨by linarith [hk1.1], by linarith [hk2.2]⟩
    have := h1 hkm
    simp only [mem_setOf_eq] at this
    linarith

lemma floor_max_unique {μ : ℝ} (hμ : 0 < μ) {k1 k2 : ℝ} (hk1 : k1 ∈ Icc 0 M.A)
    (hk2 : k2 ∈ Icc 0 M.A) (h1 : IsMaxOn (M.floorG μ) (Icc 0 M.A) k1)
    (h2 : IsMaxOn (M.floorG μ) (Icc 0 M.A) k2) : k1 = k2 := by
  rcases lt_trichotomy k1 k2 with h | h | h
  · exact (M.floor_max_unique_aux hμ hk1 hk2 h h1 h2).elim
  · exact h
  · exact (M.floor_max_unique_aux hμ hk2 hk1 h h2 h1).elim

/-- At an optimal floor `k`, the floor allocation takes values below any `κ > k` with positive
probability. -/
lemma floor_level_pos {μ : ℝ} (hμ : 0 < μ) {k : ℝ} (hk : k ∈ Icc 0 M.A)
    (hmax : IsMaxOn (M.floorG μ) (Icc 0 M.A) k) {κ : ℝ} (hκ : k < κ) :
    M.env.F {θ | max (M.demand M.c θ) k < κ} ≠ 0 := by
  intro h0
  have hae : ∀ᵐ θ ∂M.env.F, κ ≤ M.demand M.c θ := by
    have : ∀ᵐ θ ∂M.env.F, κ ≤ max (M.demand M.c θ) k := by
      rw [ae_iff]; simpa [not_le] using h0
    filter_upwards [this] with θ hθ
    rcases le_max_iff.mp hθ with h | h
    · exact h
    · exact absurd h (not_le.mpr hκ)
  by_cases hA : k < M.A
  · set k' := min κ M.A
    have hk' : k' ∈ Icc 0 M.A := ⟨le_min (hk.1.trans hκ.le) M.A_pos.le, min_le_right _ _⟩
    have hkk' : k < k' := lt_min hκ hA
    have hH := M.floorH_eq_of_ae hkk'.le (hae.mono fun θ hθ => (min_le_left κ M.A).trans hθ)
    have := hmax hk'
    simp only [mem_setOf_eq] at this
    unfold floorG at this
    rw [hH] at this
    nlinarith
  · obtain ⟨θ, h1, hθ⟩ := (hae.and M.env.ae_mem).exists
    have := (M.demand_mem M.c hθ).2
    linarith [hk.2]

/-- Benchmarks under which Nature can concentrate marginal benefit on low types. -/
def FloorBench (b : SelectionBenchmark) : Prop := b = .unknown ∨ b = .negative

lemma floorBench_mem {b : SelectionBenchmark} (hb : FloorBench b) {μ : ℝ}
    {m : ConditionalMean M.env} (h : InSelectionSet M.env μ .negative m) :
    InSelectionSet M.env μ b m := by
  rcases hb with rfl | rfl
  · exact ⟨h.1, trivial⟩
  · exact h

lemma inSelection_mZero {b : SelectionBenchmark} {μ : ℝ} {m : ConditionalMean M.env}
    (h : InSelectionSet M.env μ b m) : InMZero M.env μ m := h.1

/-- Worst case for an arbitrary implementable allocation (positive externality, floor
benchmarks): bounded by allocative surplus plus `μ` times the essential infimum. -/
lemma wc_upper_floor {μ : ℝ} (hμ : 0 < μ) {b : SelectionBenchmark} (hb : FloorBench b)
    {r : ReducedAllocation M} (hr : ReducedImplementable M r) {w : ℝ}
    (hw : ∀ m, InSelectionSet M.env μ b m → w ≤ Welfare M .positive r m) :
    ∃ e ∈ Icc 0 M.A, (∀ᵐ θ ∂M.env.F, e ≤ r θ) ∧
      w ≤ (∫ θ, M.net M.c (r θ) θ ∂M.env.F) + μ * e := by
  obtain ⟨qh, hmono, hqhm, hae⟩ := ReducedImplementable.exists_mono M hr
  have hrm := hr.1
  have hrI := hr.2.1
  obtain ⟨e, he, heae, hκ⟩ := M.env.exists_essInf r 0 M.A
    (M.env.ae_mem.mono fun θ hθ => (hrI θ hθ).1) (M.env.ae_mem.mono fun θ hθ => (hrI θ hθ).2)
  refine ⟨e, he, heae, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  have hκ' := hκ (e + ε / μ) (by have := div_pos hε hμ; linarith)
  obtain ⟨m, hm, hmle⟩ := M.env.exists_mean_lower hμ.le hrm hae hmono M.A (M.abs_le_A hqhm) hκ'
  have := hw m (M.floorBench_mem hb hm)
  rw [M.welfare_pos_eq hm.1 hrm hrI] at this
  have heq : μ * (e + ε / μ) = μ * e + ε := by field_simp
  linarith

lemma net_integral_le_floorH {r : ReducedAllocation M} (hr : ReducedImplementable M r)
    {e : ℝ} (he : e ∈ Icc 0 M.A) (hae : ∀ᵐ θ ∂M.env.F, e ≤ r θ) :
    ∫ θ, M.net M.c (r θ) θ ∂M.env.F ≤ M.floorH e :=
  integral_mono_ae (M.integrable_net M.c hr.1 hr.2.1)
    (M.integrable_net M.c (M.floor_aemeasurable M.c e) (M.floor_mem M.c he))
    (by filter_upwards [hae, M.env.ae_mem] with θ h hθ
        exact M.net_le_floor M.c hθ he ⟨h, (hr.2.1 θ hθ).2⟩)

lemma floor_monotoneOn (p k : ℝ) : MonotoneOn (fun θ => max (M.demand p θ) k) M.env.Θ :=
  fun _ ha _ hb hab => max_le_max (M.demand_monotoneOn p ha hb hab) le_rfl

/-- **Floor optimality.** At any maximizer `k` of the floor objective, the floor allocation
`max (D(c,θ)) k` is the unique robustly optimal allocation under unknown or negative selection
with a positive externality. -/
theorem floor_uniquelyOptimal {μ : ℝ} (hμ : 0 < μ) {k : ℝ} (hk : k ∈ Icc 0 M.A)
    (hmax : IsMaxOn (M.floorG μ) (Icc 0 M.A) k) {b : SelectionBenchmark} (hb : FloorBench b) :
    UniquelyRobustlyOptimal M μ .positive b (fun θ => max (M.demand M.c θ) k) := by
  set q0 : ReducedAllocation M := fun θ => max (M.demand M.c θ) k with hq0
  have hq0impl : ReducedImplementable M q0 := M.floor_implementable M.c hk
  have hq0mem := M.floor_mem M.c hk
  have hq0meas := M.floor_aemeasurable M.c k
  have hval : IsWorstCaseValue M μ .positive b q0 (M.floorG μ k) := by
    constructor
    · intro m hm
      rw [M.welfare_pos_eq hm.1 hq0meas hq0mem]
      have hmk : μ * k ≤ ∫ θ, (m θ : ℝ) * q0 θ ∂M.env.F := by
        calc μ * k = ∫ θ, (m θ : ℝ) * k ∂M.env.F := by
              rw [integral_mul_const, hm.1.2.2]
          _ ≤ ∫ θ, (m θ : ℝ) * q0 θ ∂M.env.F :=
              integral_mono_ae (hm.1.2.1.mul_const k)
                (M.integrable_mean_mul_q hm.1 hq0meas hq0mem)
                (Eventually.of_forall fun θ =>
                  mul_le_mul_of_nonneg_left (le_max_right _ _) (m θ).2)
      unfold floorG floorH
      linarith
    · intro z hz
      apply le_of_forall_pos_le_add
      intro ε hε
      have hκ := M.floor_level_pos hμ hk hmax (κ := k + ε / μ)
        (by have := div_pos hε hμ; linarith)
      obtain ⟨m, hm, hmle⟩ := M.env.exists_mean_lower hμ.le hq0meas (ae_eq_refl q0)
        (M.floor_monotoneOn M.c k) M.A (M.abs_le_A hq0mem) hκ
      have := hz m (M.floorBench_mem hb hm)
      rw [M.welfare_pos_eq hm.1 hq0meas hq0mem] at this
      have heq : μ * (k + ε / μ) = μ * k + ε := by field_simp
      unfold floorG floorH
      linarith
  refine ⟨⟨hq0impl, M.floorG μ k, hval, ?_⟩, ?_⟩
  · intro r hr w hw
    obtain ⟨e, he, hae, hwle⟩ := M.wc_upper_floor hμ hb hr hw.1
    have h1 := M.net_integral_le_floorH hr he hae
    have h2 : M.floorG μ e ≤ M.floorG μ k := hmax he
    unfold floorG at h2 ⊢
    linarith
  · rintro r ⟨hr, v, hv, hopt⟩
    have hkv : M.floorG μ k ≤ v := hopt q0 hq0impl _ hval
    obtain ⟨e, he, hae, hvle⟩ := M.wc_upper_floor hμ hb hr hv.1
    have hI := M.net_integral_le_floorH hr he hae
    have hGe : M.floorG μ e ≤ M.floorG μ k := hmax he
    have hemax : IsMaxOn (M.floorG μ) (Icc 0 M.A) e := by
      intro y hy
      have := hmax hy
      simp only [mem_setOf_eq] at this ⊢
      unfold floorG at *
      linarith
    have hek : e = k := M.floor_max_unique hμ he hk hemax hmax
    subst hek
    have hIeq : ∫ θ, M.net M.c (r θ) θ ∂M.env.F = M.floorH e := by
      unfold floorG at *; linarith
    have hint_r := M.integrable_net M.c hr.1 hr.2.1
    have hint_q := M.integrable_net M.c hq0meas hq0mem
    have hsub : Integrable (fun θ => M.net M.c (q0 θ) θ - M.net M.c (r θ) θ) M.env.F :=
      hint_q.sub hint_r
    have hdiff : (fun θ => M.net M.c (q0 θ) θ - M.net M.c (r θ) θ) =ᵐ[M.env.F] 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_ hsub).mp ?_
      · filter_upwards [hae, M.env.ae_mem] with θ h hθ
        show 0 ≤ M.net M.c (q0 θ) θ - M.net M.c (r θ) θ
        rw [sub_nonneg]
        exact M.net_le_floor M.c hθ he ⟨h, (hr.2.1 θ hθ).2⟩
      · rw [integral_sub hint_q hint_r, hIeq]
        unfold floorH
        simp
    show r =ᵐ[M.env.F] q0
    filter_upwards [hdiff, hae, M.env.ae_mem] with θ h1 h2 hθ
    by_contra hne
    have := M.net_lt_floor M.c hθ he ⟨h2, (hr.2.1 θ hθ).2⟩ hne
    simp only [Pi.zero_apply, sub_eq_zero] at h1
    rw [hq0] at h1
    linarith

end MainModel

end RobustRegulation

-- ===== Price =====
namespace RobustRegulation

namespace MainModel

variable (M : MainModel)

open Classical in
/-- A globally measurable test function equal to the demand on the rectangle. -/
def demandTest (p : ℝ) : TypeVector M.env.d → ℝ := M.env.Θ.piecewise (M.demand p) 0

lemma demandTest_measurable (p : ℝ) : Measurable (M.demandTest p) := by
  classical
  exact (M.demand_continuousOn p).measurable_piecewise continuousOn_const M.env.measurableSet_Θ

lemma demandTest_eq (p : ℝ) {θ : TypeVector M.env.d} (hθ : θ ∈ M.env.Θ) :
    M.demandTest p θ = M.demand p θ := by
  classical
  unfold demandTest; exact Set.piecewise_eq_of_mem _ _ _ hθ

lemma demandTest_bounded (p : ℝ) : M.env.Bounded (M.demandTest p) :=
  ⟨M.A, M.A_pos.le, fun θ hθ => by
    rw [M.demandTest_eq p hθ]; exact M.abs_le_A (fun θ hθ => M.demand_mem p hθ) θ hθ⟩

lemma demandTest_mono (p : ℝ) : M.env.Nondecreasing (M.demandTest p) := by
  intro a ha b hb hab
  rw [M.demandTest_eq p ha, M.demandTest_eq p hb]
  exact M.demand_monotoneOn p ha hb hab

lemma demandTest_ae (p : ℝ) : M.demandTest p =ᵐ[M.env.F] M.demand p :=
  M.env.ae_mem.mono fun θ hθ => M.demandTest_eq p hθ

/-- Under positive selection, `∫ m D ≥ μ ∫ D` for the (nondecreasing) demand. -/
lemma mean_mul_demand_ge {μ : ℝ} {m : ConditionalMean M.env}
    (hm : InSelectionSet M.env μ .positive m) (p : ℝ) :
    μ * ∫ θ, M.demand p θ ∂M.env.F ≤ ∫ θ, (m θ : ℝ) * M.demand p θ ∂M.env.F := by
  have hcov := hm.2 (M.demandTest p) (M.demandTest_measurable p) (M.demandTest_bounded p)
    (M.demandTest_mono p)
  obtain ⟨K, -, hK⟩ := M.demandTest_bounded p
  rw [M.env.cov_eq hm.1 (M.demandTest_measurable p).aestronglyMeasurable K hK] at hcov
  have h1 : ∫ θ, (m θ : ℝ) * M.demandTest p θ ∂M.env.F =
      ∫ θ, (m θ : ℝ) * M.demand p θ ∂M.env.F :=
    integral_congr_ae ((M.demandTest_ae p).mono fun θ h => by simp only [h])
  have h2 : ∫ θ, M.demandTest p θ ∂M.env.F = ∫ θ, M.demand p θ ∂M.env.F :=
    integral_congr_ae (M.demandTest_ae p)
  rw [h1, h2] at hcov
  linarith

/-- Under negative selection, `∫ m D ≤ μ ∫ D`. -/
lemma mean_mul_demand_le {μ : ℝ} {m : ConditionalMean M.env}
    (hm : InSelectionSet M.env μ .negative m) (p : ℝ) :
    ∫ θ, (m θ : ℝ) * M.demand p θ ∂M.env.F ≤ μ * ∫ θ, M.demand p θ ∂M.env.F := by
  have hcov := hm.2 (M.demandTest p) (M.demandTest_measurable p) (M.demandTest_bounded p)
    (M.demandTest_mono p)
  obtain ⟨K, -, hK⟩ := M.demandTest_bounded p
  rw [M.env.cov_eq hm.1 (M.demandTest_measurable p).aestronglyMeasurable K hK] at hcov
  have h1 : ∫ θ, (m θ : ℝ) * M.demandTest p θ ∂M.env.F =
      ∫ θ, (m θ : ℝ) * M.demand p θ ∂M.env.F :=
    integral_congr_ae ((M.demandTest_ae p).mono fun θ h => by simp only [h])
  have h2 : ∫ θ, M.demandTest p θ ∂M.env.F = ∫ θ, M.demand p θ ∂M.env.F :=
    integral_congr_ae (M.demandTest_ae p)
  rw [h1, h2] at hcov
  linarith

lemma integral_net_shift (p δ : ℝ) {q : ReducedAllocation M} (hq : AEMeasurable q M.env.F)
    (hqm : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A) :
    ∫ θ, M.net (p - δ) (q θ) θ ∂M.env.F =
      (∫ θ, M.net p (q θ) θ ∂M.env.F) + δ * ∫ θ, q θ ∂M.env.F := by
  rw [← integral_const_mul, ← integral_add (M.integrable_net p hq hqm)
    ((M.integrable_q hq hqm).const_mul δ)]
  congr 1; funext θ; unfold net; ring

/-- **Uniform subsidy.** Under positive selection with a positive externality, the allocation
`D(c-μ,θ)` is the unique robustly optimal allocation. -/
theorem price_pos_uniquelyOptimal {μ : ℝ} (hμ : 0 < μ) :
    UniquelyRobustlyOptimal M μ .positive .positive (M.demand (M.c - μ)) := by
  set q : ReducedAllocation M := M.demand (M.c - μ) with hqdef
  have hqimpl : ReducedImplementable M q := M.demand_implementable _
  have hqmem : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A := fun θ hθ => M.demand_mem _ hθ
  have hqmeas : AEMeasurable q M.env.F := M.demand_aemeasurable _
  set v := ∫ θ, M.net (M.c - μ) (q θ) θ ∂M.env.F with hv
  have hvq : v = (∫ θ, M.net M.c (q θ) θ ∂M.env.F) + μ * ∫ θ, q θ ∂M.env.F :=
    M.integral_net_shift M.c μ hqmeas hqmem
  have hconst : ∀ r : ReducedAllocation M, AEMeasurable r M.env.F →
      (∀ θ ∈ M.env.Θ, r θ ∈ Icc 0 M.A) →
      Welfare M .positive r (M.constMean μ) = ∫ θ, M.net (M.c - μ) (r θ) θ ∂M.env.F := by
    intro r hr hrm
    rw [M.welfare_pos_eq (M.constMean_mem hμ.le .unknown).1 hr hrm,
      M.integral_constMean_mul hμ.le, M.integral_net_shift M.c μ hr hrm]
  have hval : IsWorstCaseValue M μ .positive .positive q v := by
    constructor
    · intro m hm
      rw [M.welfare_pos_eq hm.1 hqmeas hqmem, hvq]
      have := M.mean_mul_demand_ge hm (M.c - μ)
      linarith
    · intro z hz
      have := hz _ (M.constMean_mem hμ.le .positive)
      rwa [hconst q hqmeas hqmem] at this
  have hbound : ∀ r, ReducedImplementable M r → ∀ w,
      IsWorstCaseValue M μ .positive .positive r w →
      w ≤ ∫ θ, M.net (M.c - μ) (r θ) θ ∂M.env.F := by
    intro r hr w hw
    have := hw.1 _ (M.constMean_mem hμ.le .positive)
    rwa [hconst r hr.1 hr.2.1] at this
  have hnetle : ∀ r, ReducedImplementable M r →
      ∫ θ, M.net (M.c - μ) (r θ) θ ∂M.env.F ≤ v := by
    intro r hr
    exact integral_mono_ae (M.integrable_net _ hr.1 hr.2.1) (M.integrable_net _ hqmeas hqmem)
      (M.env.ae_mem.mono fun θ hθ => M.net_le_demand _ hθ (hr.2.1 θ hθ))
  refine ⟨⟨hqimpl, v, hval, fun r hr w hw => (hbound r hr w hw).trans (hnetle r hr)⟩, ?_⟩
  rintro r ⟨hr, w, hw, hopt⟩
  have h1 : v ≤ w := hopt q hqimpl v hval
  have h2 := hbound r hr w hw
  have hint_r := M.integrable_net (M.c - μ) hr.1 hr.2.1
  have hint_q := M.integrable_net (M.c - μ) hqmeas hqmem
  have hsub : Integrable (fun θ => M.net (M.c - μ) (q θ) θ - M.net (M.c - μ) (r θ) θ)
      M.env.F := hint_q.sub hint_r
  have hdiff : (fun θ => M.net (M.c - μ) (q θ) θ - M.net (M.c - μ) (r θ) θ) =ᵐ[M.env.F] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hsub).mp ?_
    · filter_upwards [M.env.ae_mem] with θ hθ
      show 0 ≤ M.net (M.c - μ) (q θ) θ - M.net (M.c - μ) (r θ) θ
      rw [sub_nonneg]
      exact M.net_le_demand _ hθ (hr.2.1 θ hθ)
    · rw [integral_sub hint_q hint_r]
      have := hnetle r hr
      linarith
  show r =ᵐ[M.env.F] q
  filter_upwards [hdiff, M.env.ae_mem] with θ h1 hθ
  by_contra hne
  have := M.net_lt_demand _ hθ (hr.2.1 θ hθ) hne
  simp only [Pi.zero_apply, sub_eq_zero] at h1
  linarith

/-- **Uniform tax.** Under negative selection with a negative externality, the allocation
`D(c+μ,θ)` is the unique robustly optimal allocation. -/
theorem price_neg_uniquelyOptimal {μ : ℝ} (hμ : 0 < μ) :
    UniquelyRobustlyOptimal M μ .negative .negative (M.demand (M.c + μ)) := by
  set q : ReducedAllocation M := M.demand (M.c + μ) with hqdef
  have hqimpl : ReducedImplementable M q := M.demand_implementable _
  have hqmem : ∀ θ ∈ M.env.Θ, q θ ∈ Icc 0 M.A := fun θ hθ => M.demand_mem _ hθ
  have hqmeas : AEMeasurable q M.env.F := M.demand_aemeasurable _
  have hshift : ∀ r : ReducedAllocation M, AEMeasurable r M.env.F →
      (∀ θ ∈ M.env.Θ, r θ ∈ Icc 0 M.A) →
      ∫ θ, M.net (M.c + μ) (r θ) θ ∂M.env.F =
        (∫ θ, M.net M.c (r θ) θ ∂M.env.F) - μ * ∫ θ, r θ ∂M.env.F := by
    intro r hr hrm
    have := M.integral_net_shift M.c (-μ) hr hrm
    rw [sub_neg_eq_add] at this
    rw [this]; ring
  set v := ∫ θ, M.net (M.c + μ) (q θ) θ ∂M.env.F with hv
  have hconst : ∀ r : ReducedAllocation M, AEMeasurable r M.env.F →
      (∀ θ ∈ M.env.Θ, r θ ∈ Icc 0 M.A) →
      Welfare M .negative r (M.constMean μ) = ∫ θ, M.net (M.c + μ) (r θ) θ ∂M.env.F := by
    intro r hr hrm
    rw [M.welfare_neg_eq (M.constMean_mem hμ.le .unknown).1 hr hrm,
      M.integral_constMean_mul hμ.le, hshift r hr hrm]
  have hval : IsWorstCaseValue M μ .negative .negative q v := by
    constructor
    · intro m hm
      rw [M.welfare_neg_eq hm.1 hqmeas hqmem, hv, hshift q hqmeas hqmem]
      have := M.mean_mul_demand_le hm (M.c + μ)
      linarith
    · intro z hz
      have := hz _ (M.constMean_mem hμ.le .negative)
      rwa [hconst q hqmeas hqmem] at this
  have hbound : ∀ r, ReducedImplementable M r → ∀ w,
      IsWorstCaseValue M μ .negative .negative r w →
      w ≤ ∫ θ, M.net (M.c + μ) (r θ) θ ∂M.env.F := by
    intro r hr w hw
    have := hw.1 _ (M.constMean_mem hμ.le .negative)
    rwa [hconst r hr.1 hr.2.1] at this
  have hnetle : ∀ r, ReducedImplementable M r →
      ∫ θ, M.net (M.c + μ) (r θ) θ ∂M.env.F ≤ v := by
    intro r hr
    exact integral_mono_ae (M.integrable_net _ hr.1 hr.2.1) (M.integrable_net _ hqmeas hqmem)
      (M.env.ae_mem.mono fun θ hθ => M.net_le_demand _ hθ (hr.2.1 θ hθ))
  refine ⟨⟨hqimpl, v, hval, fun r hr w hw => (hbound r hr w hw).trans (hnetle r hr)⟩, ?_⟩
  rintro r ⟨hr, w, hw, hopt⟩
  have h1 : v ≤ w := hopt q hqimpl v hval
  have h2 := hbound r hr w hw
  have hint_r := M.integrable_net (M.c + μ) hr.1 hr.2.1
  have hint_q := M.integrable_net (M.c + μ) hqmeas hqmem
  have hsub : Integrable (fun θ => M.net (M.c + μ) (q θ) θ - M.net (M.c + μ) (r θ) θ)
      M.env.F := hint_q.sub hint_r
  have hdiff : (fun θ => M.net (M.c + μ) (q θ) θ - M.net (M.c + μ) (r θ) θ) =ᵐ[M.env.F] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hsub).mp ?_
    · filter_upwards [M.env.ae_mem] with θ hθ
      show 0 ≤ M.net (M.c + μ) (q θ) θ - M.net (M.c + μ) (r θ) θ
      rw [sub_nonneg]
      exact M.net_le_demand _ hθ (hr.2.1 θ hθ)
    · rw [integral_sub hint_q hint_r]
      have := hnetle r hr
      linarith
  show r =ᵐ[M.env.F] q
  filter_upwards [hdiff, M.env.ae_mem] with θ h1 hθ
  by_contra hne
  have := M.net_lt_demand _ hθ (hr.2.1 θ hθ) hne
  simp only [Pi.zero_apply, sub_eq_zero] at h1
  linarith

end MainModel

end RobustRegulation

open RobustRegulation in
theorem solution (M : MainModel) (μ : ℝ) (hμ : 0 < μ) :
    let qplus : ReducedAllocation M := fun θ => M.demand (M.c - μ) θ
    UniquelyRobustlyOptimal M μ .positive .positive qplus ∧
    LinearPriceImplements M (M.c - μ) qplus ∧
    ∃ floor : ℝ, floor ∈ Set.Icc (0 : ℝ) M.A ∧
      let q0 : ReducedAllocation M := fun θ => max (M.demand M.c θ) floor
      UniquelyRobustlyOptimal M μ .positive .unknown q0 ∧
      UniquelyRobustlyOptimal M μ .positive .negative q0 := by
  obtain ⟨k, hk, hmax⟩ := M.exists_floor_max μ
  exact ⟨M.price_pos_uniquelyOptimal hμ, ⟨M.demand_implementable _, fun θ _ => rfl⟩,
    k, hk, M.floor_uniquelyOptimal hμ hk hmax (Or.inl rfl),
    M.floor_uniquelyOptimal hμ hk hmax (Or.inr rfl)⟩

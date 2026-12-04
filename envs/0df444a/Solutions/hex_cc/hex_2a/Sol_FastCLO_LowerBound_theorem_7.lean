-- Prove2me | solution 1 for FastCLO.LowerBound.theorem_7
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:42:54.266005+00:00
-- url     : https://prove2.me/submissions/dbf21d51-3f3b-47f9-adaa-36712ec21311

import Mathlib
import Definitions.hex_31.hex_2c.Def_FastCLO_LowerBound_Model
import Definitions.hex_4e.hex_58.Def_FastCLO_LowerBound_NatShatters
import Definitions.hex_dd.hex_da.Def_FastCLO_LowerBound_Rho

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace
open FastCLO.LowerBound

lemma t7_integrable_dirac {X E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] (F : X → E) (a : X) : Integrable F (Measure.dirac a) :=
  (integrable_const (F a)).congr (ae_eq_dirac F).symm

lemma t7_integral_sum_dirac {X ι E : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [Fintype ι] (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i) (pts : ι → X) (F : X → E) :
    ∫ x, F x ∂(∑ i, ENNReal.ofReal (c i) • Measure.dirac (pts i)) = ∑ i, c i • F (pts i) := by
  rw [integral_finsetSum_measure
    (fun i _ => (t7_integrable_dirac F (pts i)).smul_measure ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hc i)]

lemma t7_sum_dirac_apply {X ι : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype ι] (c : ι → ℝ) (pts : ι → X) (s : Set X) :
    (∑ i, ENNReal.ofReal (c i) • Measure.dirac (pts i)) s =
      ∑ i, ENNReal.ofReal (c i) * s.indicator 1 (pts i) := by
  simp [Measure.coe_finsetSum, Measure.dirac_apply]

lemma t7_pi_sum_dirac {X A : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype A]
    (w : A → ℝ) (hw : ∀ a, 0 ≤ w a) (φ : A → X) (n : ℕ)
    [SigmaFinite (∑ x, ENNReal.ofReal (w x) • Measure.dirac (φ x))] :
    Measure.pi (fun _ : Fin n => ∑ x, ENNReal.ofReal (w x) • Measure.dirac (φ x)) =
      ∑ a : Fin n → A, ENNReal.ofReal (∏ t, w (a t)) • Measure.dirac (fun t => φ (a t)) := by
  classical
  refine Measure.pi_eq fun s _ => ?_
  rw [t7_sum_dirac_apply]
  simp_rw [t7_sum_dirac_apply]
  rw [Fintype.prod_sum]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun t _ => hw _), Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ t, φ (a t) ∈ s t
  · rw [Set.indicator_of_mem (by simpa [Set.mem_univ_pi] using h)]
    refine (Finset.prod_eq_one fun t _ => ?_).symm
    rw [Set.indicator_of_mem (h t)]
    rfl
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    rw [Set.indicator_of_notMem (by simp [Set.mem_univ_pi]; exact ⟨t, ht⟩)]
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by rw [Set.indicator_of_notMem ht])]

open Classical in
noncomputable def t7idx {p k : ℕ} (xs : Fin (k+1) → Vec p) (x : Vec p) : Fin (k+1) :=
  if h : ∃ j, xs j = x then h.choose else Fin.last k

lemma t7idx_xs {p k : ℕ} {xs : Fin (k+1) → Vec p} (hxs : Function.Injective xs) (j : Fin (k+1)) :
    t7idx xs (xs j) = j := by
  classical
  have h : ∃ j', xs j' = xs j := ⟨j, rfl⟩
  unfold t7idx
  rw [dif_pos h]
  exact hxs h.choose_spec

lemma t7idx_out {p k : ℕ} {xs : Fin (k+1) → Vec p} {x : Vec p} (h : x ∉ Set.range xs) :
    t7idx xs x = Fin.last k := by
  unfold t7idx
  rw [dif_neg (by simpa using h)]

lemma t7idx_meas {p k : ℕ} (xs : Fin (k+1) → Vec p) : Measurable (t7idx xs) := by
  refine measurable_to_countable' fun j => ?_
  by_cases hj : j = Fin.last k
  · have : (t7idx xs ⁻¹' {j})ᶜ ⊆ Set.range xs := by
      intro x hx
      by_contra h
      apply hx
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      rw [t7idx_out h, hj]
    exact ((Set.finite_range xs).subset this).measurableSet.of_compl
  · have : t7idx xs ⁻¹' {j} ⊆ Set.range xs := by
      intro x hx
      by_contra h
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [t7idx_out h] at hx
      exact hj hx.symm
    exact ((Set.finite_range xs).subset this).measurableSet

noncomputable def t7kernel {p d k : ℕ} (xs : Fin (k+1) → Vec p) (r : Fin (k+1) → Bool → ℝ)
    (y : Fin (k+1) → Bool → Vec d) : Kernel (Vec p) (Vec d) :=
  (Kernel.ofFunOfCountable fun j => ∑ ℓ, ENNReal.ofReal (r j ℓ) • Measure.dirac (y j ℓ)).comap
    (t7idx xs) (t7idx_meas xs)

lemma t7kernel_apply {p d k : ℕ} (xs : Fin (k+1) → Vec p) (r : Fin (k+1) → Bool → ℝ)
    (y : Fin (k+1) → Bool → Vec d) (x : Vec p) :
    t7kernel xs r y x = ∑ ℓ, ENNReal.ofReal (r (t7idx xs x) ℓ) • Measure.dirac (y (t7idx xs x) ℓ) :=
  rfl

/-- Data of a finitely supported instance. -/
structure T7Data (p d k : ℕ) where
  xs : Fin (k+1) → Vec p
  m : Fin (k+1) → ℝ
  r : Fin (k+1) → Bool → ℝ
  y : Fin (k+1) → Bool → Vec d
  hxs : Function.Injective xs
  hm : ∀ j, 0 ≤ m j
  hm1 : ∑ j, m j = 1
  hr : ∀ j ℓ, 0 ≤ r j ℓ
  hr1 : ∀ j, ∑ ℓ, r j ℓ = 1
  hy : ∀ j ℓ, ‖y j ℓ‖ ≤ 1

noncomputable def T7Data.inst {p d k : ℕ} (D : T7Data p d k) : Instance p d where
  μ := ∑ j, ENNReal.ofReal (D.m j) • Measure.dirac (D.xs j)
  κ := t7kernel D.xs D.r D.y
  isProb := ⟨by
    rw [t7_sum_dirac_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => D.hm j), D.hm1, ENNReal.ofReal_one]⟩
  isMarkov := ⟨fun x => ⟨by
    rw [t7kernel_apply, t7_sum_dirac_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => D.hr _ j), D.hr1, ENNReal.ofReal_one]⟩⟩
  boundedY := fun x => by
    rw [t7kernel_apply, t7_sum_dirac_apply]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [Set.indicator_of_notMem (by simpa using D.hy _ ℓ), mul_zero]

lemma T7Data.joint_eq {p d k : ℕ} (D : T7Data p d k) :
    D.inst.joint = ∑ x : Fin (k+1) × Bool, ENNReal.ofReal (D.m x.1 * D.r x.1 x.2) •
      Measure.dirac (D.xs x.1, D.y x.1 x.2) := by
  ext s hs
  rw [Instance.joint, Measure.compProd_apply hs, t7_sum_dirac_apply]
  show ∫⁻ a, t7kernel D.xs D.r D.y a (Prod.mk a ⁻¹' s)
    ∂(∑ j, ENNReal.ofReal (D.m j) • Measure.dirac (D.xs j)) = _
  rw [lintegral_finsetSum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac, t7kernel_apply, t7idx_xs D.hxs,
    t7_sum_dirac_apply]
  rw [Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun j => ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_congr _ _ fun ℓ => ?_
  rw [ENNReal.ofReal_mul (D.hm j), mul_assoc]
  congr 2

lemma T7Data.fstar_eq {p d k : ℕ} (D : T7Data p d k) (x : Vec p) :
    D.inst.fstar x = ∑ ℓ, D.r (t7idx D.xs x) ℓ • D.y (t7idx D.xs x) ℓ := by
  show ∫ y, y ∂(t7kernel D.xs D.r D.y x) = _
  rw [t7kernel_apply, t7_integral_sum_dirac _ (fun ℓ => D.hr _ ℓ)]

lemma T7Data.regret_eq {p d k : ℕ} (D : T7Data p d k) (P : Polytope d) (n : ℕ)
    (alg : (Fin n → Vec p × Vec d) → Vec p → Vec d) :
    regret P D.inst n alg = ∑ a : Fin n → Fin (k+1) × Bool,
      (∏ t, D.m (a t).1 * D.r (a t).1 (a t).2) *
      ∑ j, D.m j * (⟪D.inst.fstar (D.xs j),
        alg (fun t => (D.xs (a t).1, D.y (a t).1 (a t).2)) (D.xs j)⟫_ℝ -
          optVal P D.inst (D.xs j)) := by
  have hw : ∀ x : Fin (k+1) × Bool, 0 ≤ D.m x.1 * D.r x.1 x.2 :=
    fun x => mul_nonneg (D.hm _) (D.hr _ _)
  have hs : D.inst.sample n = ∑ a : Fin n → Fin (k+1) × Bool,
      ENNReal.ofReal (∏ t, D.m (a t).1 * D.r (a t).1 (a t).2) •
        Measure.dirac (fun t => (D.xs (a t).1, D.y (a t).1 (a t).2)) := by
    rw [Instance.sample]
    have hj := D.joint_eq
    haveI : SigmaFinite (∑ x : Fin (k+1) × Bool, ENNReal.ofReal (D.m x.1 * D.r x.1 x.2) •
        Measure.dirac (D.xs x.1, D.y x.1 x.2)) := by rw [← hj]; unfold Instance.joint; infer_instance
    simp_rw [hj]
    exact t7_pi_sum_dirac (fun x : Fin (k+1) × Bool => D.m x.1 * D.r x.1 x.2) hw
      (fun x : Fin (k+1) × Bool => (D.xs x.1, D.y x.1 x.2)) n
  rw [regret, hs, t7_integral_sum_dirac _ (fun a => Finset.prod_nonneg fun t _ => hw (a t))]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [smul_eq_mul]
  congr 1
  show ∫ x, _ ∂(∑ j, ENNReal.ofReal (D.m j) • Measure.dirac (D.xs j)) = _
  rw [t7_integral_sum_dirac _ D.hm]
  simp [smul_eq_mul]

lemma t7_Z_convex {d : ℕ} (P : Polytope d) : Convex ℝ P.Z := by
  intro x hx y hy a c ha hc hac i
  have h1 := hx i
  have h2 := hy i
  simp only [inner_add_right, inner_smul_right]
  have hb : a * P.b i + c * P.b i = P.b i := by rw [← add_mul, hac, one_mul]
  linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hc]

lemma t7_Z_compact {d : ℕ} (P : Polytope d) : IsCompact P.Z := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : P.Z = ⋂ i, {z : Vec d | ⟪P.A i, z⟫_ℝ ≤ P.b i} := by
      ext z; simp [Polytope.Z]
    rw [this]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · exact (Metric.isBounded_closedBall (x := (0 : Vec d)) (r := P.B)).subset fun z hz => by
      simpa using P.bounded z hz

lemma t7_ext_lower {d : ℕ} (P : Polytope d) (f : Vec d) (c : ℝ)
    (h : ∀ z ∈ P.ext, c ≤ ⟪f, z⟫_ℝ) : ∀ z ∈ P.Z, c ≤ ⟪f, z⟫_ℝ := by
  have hKM := closure_convexHull_extremePoints (t7_Z_compact P) (t7_Z_convex P)
  have hconv : Convex ℝ {z : Vec d | c ≤ ⟪f, z⟫_ℝ} :=
    convex_halfSpace_ge (f := fun z => ⟪f, z⟫_ℝ)
      ⟨fun x y => inner_add_right _ _ _, fun a x => inner_smul_right _ _ _⟩ c
  have hH : convexHull ℝ P.ext ⊆ {z | c ≤ ⟪f, z⟫_ℝ} := convexHull_min h hconv
  intro z hz
  rw [← hKM] at hz
  exact closure_minimal hH (isClosed_le continuous_const (by fun_prop)) hz

lemma t7_sep {d : ℕ} (P : Polytope d) (z : Vec d) (hz : z ∈ P.ext) :
    ∃ u : Vec d, ‖u‖ ≤ 1 ∧ ∀ z' ∈ P.ext, z' ≠ z → rho P ≤ ⟪u, z' - z⟫_ℝ := by
  by_cases hne : (P.ext \ {z}).Nonempty
  swap
  · exact ⟨0, by simp, fun z' hz' hne' => absurd ⟨z', hz', hne'⟩ hne⟩
  by_cases hr : rho P ≤ 0
  · exact ⟨0, by simp, fun z' _ _ => by simpa using hr⟩
  push_neg at hr
  set K := closure (convexHull ℝ (P.ext \ {z}))
  have hKc : Convex ℝ K := (convex_convexHull ℝ _).closure
  have hKn : K.Nonempty := (hne.mono (subset_convexHull ℝ _)).mono subset_closure
  obtain ⟨v, hvK, hv⟩ :=
    exists_norm_eq_iInf_of_complete_convex hKn isClosed_closure.isComplete hKc z
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hKc hvK).1 hv
  have hrho : rho P ≤ ‖z - v‖ := by
    have hsub : convexHull ℝ (P.ext \ {z}) ⊆ {y | rho P ≤ ‖z - y‖} := by
      intro y hy
      simp only [Set.mem_setOf_eq]
      unfold rho
      refine csInf_le ⟨0, ?_⟩ ⟨z, hz, y, hy, rfl⟩
      rintro r ⟨_, _, _, _, rfl⟩
      exact norm_nonneg _
    exact closure_minimal hsub (isClosed_le continuous_const (by fun_prop)) hvK
  have hpos : 0 < ‖v - z‖ := by rw [norm_sub_rev]; linarith
  refine ⟨‖v - z‖⁻¹ • (v - z), ?_, fun z' hz' hne' => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
  have hz'K : z' ∈ K := subset_closure (subset_convexHull ℝ _ ⟨hz', hne'⟩)
  have h1 := hinner z' hz'K
  have key : ‖v - z‖ ^ 2 ≤ ⟪v - z, z' - z⟫_ℝ := by
    have e1 : z' - z = (z' - v) + (v - z) := by abel
    have e2 : v - z = -(z - v) := by abel
    rw [e1, inner_add_right, real_inner_self_eq_norm_sq]
    have : ⟪v - z, z' - v⟫_ℝ = -⟪z - v, z' - v⟫_ℝ := by rw [e2, inner_neg_left]
    linarith
  rw [real_inner_smul_left]
  calc rho P ≤ ‖v - z‖ := by rw [norm_sub_rev]; exact hrho
    _ = ‖v - z‖⁻¹ * ‖v - z‖ ^ 2 := by field_simp
    _ ≤ ‖v - z‖⁻¹ * ⟪v - z, z' - z⟫_ℝ := by gcongr

lemma t7_opt_facts {p d : ℕ} (P : Polytope d) (I : Instance p d) (x : Vec p) (z : Vec d)
    (hz : z ∈ P.ext) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ z' ∈ P.ext, z' ≠ z → ⟪I.fstar x, z⟫_ℝ + g ≤ ⟪I.fstar x, z'⟫_ℝ) :
    z ∈ Zstar P I x ∧ optVal P I x = ⟪I.fstar x, z⟫_ℝ ∧
      ((∃ z' ∈ P.ext, z' ≠ z) → g ≤ gap P I x) := by
  have hmin : ∀ z' ∈ P.Z, ⟪I.fstar x, z⟫_ℝ ≤ ⟪I.fstar x, z'⟫_ℝ := by
    refine t7_ext_lower P _ _ fun z' hz' => ?_
    by_cases h : z' = z
    · rw [h]
    · linarith [hgap z' hz' h]
  have hZs : z ∈ Zstar P I x := ⟨hz.1, hmin⟩
  have hopt : optVal P I x = ⟪I.fstar x, z⟫_ℝ := by
    apply le_antisymm
    · exact csInf_le ⟨⟪I.fstar x, z⟫_ℝ, by rintro _ ⟨w, hw, rfl⟩; exact hmin w hw⟩ ⟨z, hz.1, rfl⟩
    · exact le_csInf ⟨_, z, hz.1, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hmin w hw)
  refine ⟨hZs, hopt, fun ⟨z', hz', hne⟩ => ?_⟩
  have hz'n : z' ∉ Zstar P I x := fun h => by
    have := h.2 z hz.1
    linarith [hgap z' hz' hne]
  unfold gap
  rw [if_neg (fun h => hz'n (by rw [h]; exact hz'.1)), hopt]
  have : ⟪I.fstar x, z⟫_ℝ + g ≤
      sInf ((fun w => ⟪I.fstar x, w⟫_ℝ) '' (P.ext \ Zstar P I x)) := by
    refine le_csInf ⟨_, z', ⟨hz', hz'n⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw, hwn⟩, rfl⟩
    exact hgap w hw (fun h => hwn (by rw [h]; exact hZs))
  linarith

lemma t7_zero_facts {p d : ℕ} (P : Polytope d) (I : Instance p d) (x : Vec p)
    (h : I.fstar x = 0) :
    Zstar P I x = P.Z ∧ gap P I x = 0 ∧ optVal P I x = 0 := by
  have hZ : Zstar P I x = P.Z := by
    ext z; simp [Zstar, h]
  refine ⟨hZ, by unfold gap; rw [if_pos hZ], ?_⟩
  unfold optVal
  simp only [h, inner_zero_left]
  rw [Set.Nonempty.image_const (s := P.Z) P.nonempty 0, csInf_singleton]

lemma t7_bhatt {A : Type*} [Fintype A] (n : ℕ) (w0 w1 : A → ℝ) (h0 : ∀ x, 0 ≤ w0 x)
    (h1 : ∀ x, 0 ≤ w1 x) (s0 : ∑ x, w0 x = 1) (s1 : ∑ x, w1 x = 1) :
    (∑ x, Real.sqrt (w0 x * w1 x)) ^ (2 * n) ≤
      2 * ∑ a : Fin n → A, min (∏ t, w0 (a t)) (∏ t, w1 (a t)) := by
  classical
  set W0 : (Fin n → A) → ℝ := fun a => ∏ t, w0 (a t)
  set W1 : (Fin n → A) → ℝ := fun a => ∏ t, w1 (a t)
  have hW0 : ∀ a, 0 ≤ W0 a := fun a => Finset.prod_nonneg fun t _ => h0 _
  have hW1 : ∀ a, 0 ≤ W1 a := fun a => Finset.prod_nonneg fun t _ => h1 _
  have hS0 : ∑ a, W0 a = 1 := by
    simp only [W0]
    rw [← Fintype.prod_sum (fun _ : Fin n => w0)]
    simp [s0]
  have hS1 : ∑ a, W1 a = 1 := by
    simp only [W1]
    rw [← Fintype.prod_sum (fun _ : Fin n => w1)]
    simp [s1]
  have hbc : ∑ a, Real.sqrt (W0 a * W1 a) = (∑ x, Real.sqrt (w0 x * w1 x)) ^ n := by
    have : ∀ a : Fin n → A, Real.sqrt (W0 a * W1 a) = ∏ t, Real.sqrt (w0 (a t) * w1 (a t)) := by
      intro a
      rw [← Real.sqrt_sq (Finset.prod_nonneg fun t _ => Real.sqrt_nonneg _), ← Finset.prod_pow]
      congr 1
      simp only [W0, W1]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [Real.sq_sqrt (mul_nonneg (h0 _) (h1 _))]
    simp_rw [this]
    rw [← Fintype.prod_sum (fun (_ : Fin n) (x : A) => Real.sqrt (w0 x * w1 x))]
    simp
  have hcs : (∑ a, Real.sqrt (W0 a * W1 a)) ^ 2 ≤
      (∑ a, min (W0 a) (W1 a)) * ∑ a, max (W0 a) (W1 a) := by
    have e : ∀ a, Real.sqrt (W0 a * W1 a) =
        Real.sqrt (min (W0 a) (W1 a)) * Real.sqrt (max (W0 a) (W1 a)) := by
      intro a
      rw [← Real.sqrt_mul (le_min (hW0 a) (hW1 a)), min_mul_max]
    simp_rw [e]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun a => Real.sqrt (min (W0 a) (W1 a)))
      (fun a => Real.sqrt (max (W0 a) (W1 a)))
    simp_rw [Real.sq_sqrt (le_min (hW0 _) (hW1 _)),
      Real.sq_sqrt (le_trans (hW0 _) (le_max_left _ _))] at this
    exact this
  have hmax : ∑ a, max (W0 a) (W1 a) ≤ 2 := by
    calc ∑ a, max (W0 a) (W1 a) ≤ ∑ a, (W0 a + W1 a) :=
          Finset.sum_le_sum fun a _ => max_le (by linarith [hW1 a]) (by linarith [hW0 a])
      _ = 2 := by rw [Finset.sum_add_distrib, hS0, hS1]; norm_num
  have hmin0 : 0 ≤ ∑ a, min (W0 a) (W1 a) :=
    Finset.sum_nonneg fun a _ => le_min (hW0 a) (hW1 a)
  rw [pow_mul', ← hbc]
  nlinarith

noncomputable def t7m (k : ℕ) (q : ℝ) (j : Fin (k+1)) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (1 - k * q) (fun _ => q) j

noncomputable def t7r {k : ℕ} (ζ : ℝ) (b : Fin k → Bool) (j : Fin (k+1)) (ℓ : Bool) : ℝ :=
  Fin.lastCases (motive := fun _ => ℝ) (1 / 2)
    (fun i => if ℓ = b i then (1 + ζ) / 2 else (1 - ζ) / 2) j

noncomputable def t7y {d k : ℕ} (ζ : ℝ) (u u' : Fin k → Vec d) (j : Fin (k+1)) (ℓ : Bool) :
    Vec d :=
  Fin.lastCases (motive := fun _ => Vec d) 0
    (fun i => if ℓ then ((1 + ζ) / 2) • u i - ((1 - ζ) / 2) • u' i
      else ((1 + ζ) / 2) • u' i - ((1 - ζ) / 2) • u i) j

@[simp] lemma t7m_last (k : ℕ) (q : ℝ) : t7m k q (Fin.last k) = 1 - k * q := by
  simp [t7m]
@[simp] lemma t7m_cs (k : ℕ) (q : ℝ) (i : Fin k) : t7m k q i.castSucc = q := by
  simp [t7m]
@[simp] lemma t7r_last {k : ℕ} (ζ : ℝ) (b : Fin k → Bool) (ℓ : Bool) :
    t7r ζ b (Fin.last k) ℓ = 1 / 2 := by simp [t7r]
@[simp] lemma t7r_cs {k : ℕ} (ζ : ℝ) (b : Fin k → Bool) (i : Fin k) (ℓ : Bool) :
    t7r ζ b i.castSucc ℓ = if ℓ = b i then (1 + ζ) / 2 else (1 - ζ) / 2 := by simp [t7r]
@[simp] lemma t7y_last {d k : ℕ} (ζ : ℝ) (u u' : Fin k → Vec d) (ℓ : Bool) :
    t7y ζ u u' (Fin.last k) ℓ = 0 := by simp [t7y]
@[simp] lemma t7y_cs {d k : ℕ} (ζ : ℝ) (u u' : Fin k → Vec d) (i : Fin k) (ℓ : Bool) :
    t7y ζ u u' i.castSucc ℓ = if ℓ then ((1 + ζ) / 2) • u i - ((1 - ζ) / 2) • u' i
      else ((1 + ζ) / 2) • u' i - ((1 - ζ) / 2) • u i := by simp [t7y]

lemma t7m_nonneg {k : ℕ} {q : ℝ} (hq : 0 ≤ q) (hkq : k * q ≤ 1) (j : Fin (k+1)) :
    0 ≤ t7m k q j := by
  induction j using Fin.lastCases with
  | last => simp; linarith
  | cast i => simpa using hq

lemma t7m_sum (k : ℕ) (q : ℝ) : ∑ j, t7m k q j = 1 := by
  rw [Fin.sum_univ_castSucc]; simp

lemma t7r_nonneg {k : ℕ} {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (b : Fin k → Bool) (j ℓ) :
    0 ≤ t7r ζ b j ℓ := by
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp only [t7r_cs]; split_ifs <;> linarith

lemma t7r_sum {k : ℕ} (ζ : ℝ) (b : Fin k → Bool) (j) : ∑ ℓ, t7r ζ b j ℓ = 1 := by
  induction j using Fin.lastCases with
  | last => simp [Fintype.sum_bool]
  | cast i => cases h : b i <;> simp [Fintype.sum_bool, h] <;> ring

lemma t7y_norm {d k : ℕ} {ζ : ℝ} (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1) (u u' : Fin k → Vec d)
    (hu : ∀ i, ‖u i‖ ≤ 1) (hu' : ∀ i, ‖u' i‖ ≤ 1) (j ℓ) : ‖t7y ζ u u' j ℓ‖ ≤ 1 := by
  have key : ∀ a c : Vec d, ‖a‖ ≤ 1 → ‖c‖ ≤ 1 →
      ‖((1 + ζ) / 2) • a - ((1 - ζ) / 2) • c‖ ≤ 1 := by
    intro a c ha hc
    calc _ ≤ ‖((1 + ζ) / 2) • a‖ + ‖((1 - ζ) / 2) • c‖ := norm_sub_le _ _
      _ = (1 + ζ) / 2 * ‖a‖ + (1 - ζ) / 2 * ‖c‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
            Real.norm_of_nonneg (by linarith)]
      _ ≤ (1 + ζ) / 2 * 1 + (1 - ζ) / 2 * 1 := by gcongr <;> linarith
      _ = 1 := by ring
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp only [t7y_cs]; split_ifs
              · exact key _ _ (hu i) (hu' i)
              · exact key _ _ (hu' i) (hu i)

lemma t7_fstar_cs {d k : ℕ} (ζ : ℝ) (b : Fin k → Bool) (u u' : Fin k → Vec d) (i : Fin k) :
    ∑ ℓ, t7r ζ b i.castSucc ℓ • t7y ζ u u' i.castSucc ℓ = ζ • (if b i then u i else u' i) := by
  cases h : b i <;> simp [Fintype.sum_bool, h] <;> module

lemma t7_bc_sum {k : ℕ} {q ζ : ℝ} (hq : 0 ≤ q) (hkq : k * q ≤ 1) (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1)
    (b : Fin k → Bool) (i : Fin k) :
    1 - q * ζ ^ 2 ≤ ∑ x : Fin (k+1) × Bool, Real.sqrt (t7m k q x.1 * t7r ζ b x.1 x.2 *
      (t7m k q x.1 * t7r ζ (Function.update b i (!b i)) x.1 x.2)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlast : ∑ ℓ : Bool, Real.sqrt (t7m k q (Fin.last k) * t7r ζ b (Fin.last k) ℓ *
      (t7m k q (Fin.last k) * t7r ζ (Function.update b i (!b i)) (Fin.last k) ℓ)) =
      1 - k * q := by
    simp only [t7m_last, t7r_last]
    rw [Real.sqrt_mul_self (by nlinarith)]
    simp [Fintype.sum_bool]; ring
  rw [hlast]
  have hcs : ∀ i' : Fin k, q - (if i' = i then q * ζ ^ 2 else 0) ≤
      ∑ ℓ : Bool, Real.sqrt (t7m k q i'.castSucc * t7r ζ b i'.castSucc ℓ *
        (t7m k q i'.castSucc * t7r ζ (Function.update b i (!b i)) i'.castSucc ℓ)) := by
    intro i'
    simp only [t7m_cs, t7r_cs]
    by_cases hi : i' = i
    · subst hi
      simp only [Function.update_self, if_true]
      have hs : (q * (1 - ζ ^ 2) / 2) ≤
          Real.sqrt (q * ((1 + ζ) / 2) * (q * ((1 - ζ) / 2))) := by
        have : 0 ≤ 1 - ζ ^ 2 := by nlinarith
        rw [Real.le_sqrt (by positivity)
          (mul_nonneg (mul_nonneg hq (by linarith)) (mul_nonneg hq (by linarith)))]
        nlinarith [mul_nonneg (mul_nonneg hq hq) (mul_nonneg this (sq_nonneg ζ))]
      have hs' : Real.sqrt (q * ((1 - ζ) / 2) * (q * ((1 + ζ) / 2))) =
          Real.sqrt (q * ((1 + ζ) / 2) * (q * ((1 - ζ) / 2))) := by ring_nf
      cases h : b i' <;> simp [Fintype.sum_bool, h] <;> linarith
    · simp only [Function.update_of_ne hi, if_neg hi, sub_zero]
      have e : ∀ ℓ : Bool, Real.sqrt (q * (if ℓ = b i' then (1 + ζ) / 2 else (1 - ζ) / 2) *
          (q * (if ℓ = b i' then (1 + ζ) / 2 else (1 - ζ) / 2))) =
          q * (if ℓ = b i' then (1 + ζ) / 2 else (1 - ζ) / 2) := fun ℓ =>
        Real.sqrt_mul_self (mul_nonneg hq (by split_ifs <;> linarith))
      simp_rw [e]
      cases h : b i' <;> simp [Fintype.sum_bool, h] <;> ring_nf <;> rfl
  have := Finset.sum_le_sum fun i' (_ : i' ∈ Finset.univ) => hcs i'
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i] at this
  simp only [Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at this
  linarith

lemma t7_num (n : ℕ) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) (hnt : n * t = 1) :
    Real.exp (-(4 / 3)) ≤ (1 - t) ^ n := by
  have hE : 1 ≤ (1 - t) * Real.exp (4 / 3 * t) := by
    have := Real.add_one_le_exp (4 / 3 * t)
    nlinarith
  have h1 : Real.exp (-(4 / 3) * t) ≤ 1 - t := by
    have hm : Real.exp (-(4 / 3) * t) * Real.exp (4 / 3 * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (-(4 / 3) * t)]
  calc Real.exp (-(4 / 3)) = Real.exp (-(4 / 3) * t) ^ n := by
        rw [← Real.exp_nat_mul]; congr 1; linear_combination (4 / 3) * hnt
    _ ≤ (1 - t) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le h1 n

lemma t7_wsum {k : ℕ} (q ζ : ℝ) (b : Fin k → Bool) :
    ∑ x : Fin (k+1) × Bool, t7m k q x.1 * t7r ζ b x.1 x.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, t7r_sum, mul_one]
  exact t7m_sum k q

lemma t7_pair {k n : ℕ} {q ζ : ℝ} (hq : 0 ≤ q) (hkq : k * q ≤ 1) (h0 : 0 ≤ ζ) (h1 : ζ ≤ 1)
    (ht : q * ζ ^ 2 ≤ 1 / 4) (hnt : n * (q * ζ ^ 2) = 1) (b : Fin k → Bool) (i : Fin k) :
    Real.exp (-(8 / 3)) / 2 ≤ ∑ a : Fin n → Fin (k+1) × Bool,
      min (∏ t, t7m k q (a t).1 * t7r ζ b (a t).1 (a t).2)
        (∏ t, t7m k q (a t).1 * t7r ζ (Function.update b i (!b i)) (a t).1 (a t).2) := by
  have hb := t7_bhatt n (fun x : Fin (k+1) × Bool => t7m k q x.1 * t7r ζ b x.1 x.2)
    (fun x => t7m k q x.1 * t7r ζ (Function.update b i (!b i)) x.1 x.2)
    (fun x => mul_nonneg (t7m_nonneg hq hkq _) (t7r_nonneg h0 h1 _ _ _))
    (fun x => mul_nonneg (t7m_nonneg hq hkq _) (t7r_nonneg h0 h1 _ _ _))
    (t7_wsum q ζ b) (t7_wsum q ζ _)
  beta_reduce at hb
  have hbc := t7_bc_sum hq hkq h0 h1 b i
  have hnum := t7_num n (q * ζ ^ 2) (by positivity) ht hnt
  have hq1 : 0 ≤ 1 - q * ζ ^ 2 := by linarith
  have : Real.exp (-(8 / 3)) ≤ (∑ x : Fin (k+1) × Bool, Real.sqrt (t7m k q x.1 * t7r ζ b x.1 x.2 *
      (t7m k q x.1 * t7r ζ (Function.update b i (!b i)) x.1 x.2))) ^ (2 * n) :=
    calc Real.exp (-(8 / 3)) = Real.exp (-(4 / 3)) ^ 2 := by
          rw [← Real.exp_nat_mul]; norm_num
      _ ≤ ((1 - q * ζ ^ 2) ^ n) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hnum 2
      _ = (1 - q * ζ ^ 2) ^ (2 * n) := by ring
      _ ≤ _ := pow_le_pow_left₀ hq1 hbc _
  linarith

lemma t7_flip_inv {k : ℕ} (i : Fin k) :
    Function.Involutive (fun b : Fin k → Bool => Function.update b i (!b i)) := by
  intro b
  simp

lemma t7_assouad {k : ℕ} {Ω V : Type*} [Fintype Ω] [DecidableEq V] (i : Fin k)
    (W : (Fin k → Bool) → Ω → ℝ) (hW : ∀ b a, 0 ≤ W b a) (G : Ω → V)
    (tgt : (Fin k → Bool) → V) (htgt : ∀ b, tgt b ≠ tgt (Function.update b i (!b i)))
    (c : ℝ) (hc : ∀ b, c ≤ ∑ a, min (W b a) (W (Function.update b i (!b i)) a)) :
    2 ^ k * c / 2 ≤ ∑ b, ∑ a, W b a * (if G a = tgt b then 0 else 1) := by
  classical
  set e := Function.Involutive.toPerm _ (t7_flip_inv i)
  set E : (Fin k → Bool) → ℝ := fun b => ∑ a, W b a * (if G a = tgt b then 0 else 1)
  have hswap : ∑ b, E (e b) = ∑ b, E b := Equiv.sum_comp e E
  have hpt : ∀ b, c ≤ E b + E (e b) := by
    intro b
    refine (hc b).trans ?_
    simp only [E, e, Function.Involutive.coe_toPerm, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a _ => ?_
    by_cases h : G a = tgt b
    · have h' : G a ≠ tgt (Function.update b i (!b i)) := h ▸ htgt b
      rw [if_pos h, if_neg h']
      linarith [min_le_right (W b a) (W (Function.update b i (!b i)) a)]
    · rw [if_neg h]
      have := hW (Function.update b i (!b i)) a
      split_ifs <;> linarith [min_le_left (W b a) (W (Function.update b i (!b i)) a)]
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hpt b
  rw [Finset.sum_add_distrib, hswap] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hsum
  show 2 ^ k * c / 2 ≤ ∑ b, E b
  linarith

open Classical in
lemma t7_main {p d : ℕ} (P : Polytope d) (Pi : Set (Vec p → Vec d))
    (hPi : ∀ π ∈ Pi, IsPolicy P π) (k n : ℕ) (xs : Fin (k+1) → Vec p)
    (hxs : Function.Injective xs) (s s' : Fin (k+1) → Vec d)
    (hss : ∀ j, s j ≠ s' j) (hs : ∀ j, s j ∈ P.ext) (hs' : ∀ j, s' j ∈ P.ext)
    (hpat : ∀ B : Fin (k+1) → Bool, ∃ π ∈ Pi, ∀ j, π (xs j) = if B j then s j else s' j)
    (α ζ q : ℝ) (hρ : 0 < rho P) (hζ0 : 0 < ζ) (hζ1 : ζ ≤ 1) (hq : 0 ≤ q)
    (hkq : k * q ≤ 1) (ht : q * ζ ^ 2 ≤ 1 / 4) (hnt : n * (q * ζ ^ 2) = 1)
    (hnoise : ∀ δ, ζ * rho P ≤ δ → k * q ≤ (P.B / rho P * δ / P.B) ^ α)
    (alg : (Fin n → Vec p × Vec d) → Vec p → Vec d) (halg : ∀ D, alg D ∈ Pi) :
    ∃ I : Instance p d, (∃ πs ∈ Pi, ∀ x, πs x ∈ Zstar P I x) ∧
      NoiseCond P I α (P.B / rho P) ∧
      ζ * rho P * (k * q) * (Real.exp (-(8 / 3)) / 4) ≤ regret P I n alg := by
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Fin k → Vec d, (∀ i, ‖u i‖ ≤ 1) ∧
      ∀ i, ∀ z' ∈ P.ext, z' ≠ s i.castSucc → rho P ≤ ⟪u i, z' - s i.castSucc⟫_ℝ := by
    choose u hu1 hu2 using fun i : Fin k => t7_sep P (s i.castSucc) (hs _)
    exact ⟨u, hu1, hu2⟩
  obtain ⟨u', hu1', hu2'⟩ : ∃ u : Fin k → Vec d, (∀ i, ‖u i‖ ≤ 1) ∧
      ∀ i, ∀ z' ∈ P.ext, z' ≠ s' i.castSucc → rho P ≤ ⟪u i, z' - s' i.castSucc⟫_ℝ := by
    choose u hu1 hu2 using fun i : Fin k => t7_sep P (s' i.castSucc) (hs' _)
    exact ⟨u, hu1, hu2⟩
  let D : (Fin k → Bool) → T7Data p d k := fun b =>
    { xs := xs, m := t7m k q, r := t7r ζ b, y := t7y ζ u u', hxs := hxs,
      hm := t7m_nonneg hq hkq, hm1 := t7m_sum k q, hr := t7r_nonneg hζ0.le hζ1 b,
      hr1 := t7r_sum ζ b, hy := t7y_norm hζ0.le hζ1 u u' hu1 hu1' }
  have hDm : ∀ b, (D b).m = t7m k q := fun b => rfl
  have hDr : ∀ b, (D b).r = t7r ζ b := fun b => rfl
  have hDy : ∀ b, (D b).y = t7y ζ u u' := fun b => rfl
  have hDx : ∀ b, (D b).xs = xs := fun b => rfl
  let tgt : (Fin k → Bool) → Fin k → Vec d := fun b i =>
    if b i then s i.castSucc else s' i.castSucc
  have htgt_ext : ∀ b i, tgt b i ∈ P.ext := fun b i => by
    simp only [tgt]; split_ifs; exacts [hs _, hs' _]
  have hoth : ∀ b i, ∃ z' ∈ P.ext, z' ≠ tgt b i := fun b i => by
    simp only [tgt]
    split_ifs
    · exact ⟨_, hs' _, (hss _).symm⟩
    · exact ⟨_, hs _, hss _⟩
  have hf_cs : ∀ b i, (D b).inst.fstar (xs i.castSucc) =
      ζ • (if b i then u i else u' i) := by
    intro b i
    rw [T7Data.fstar_eq, hDx, hDr, hDy, t7idx_xs hxs]
    exact t7_fstar_cs ζ b u u' i
  have hf_last : ∀ b x, t7idx xs x = Fin.last k → (D b).inst.fstar x = 0 := by
    intro b x h
    rw [T7Data.fstar_eq, hDx, hDr, hDy, h]
    simp
  have aux : ∀ w z z' : Vec d, rho P ≤ ⟪w, z' - z⟫_ℝ →
      ⟪ζ • w, z⟫_ℝ + ζ * rho P ≤ ⟪ζ • w, z'⟫_ℝ := by
    intro w z z' h
    rw [real_inner_smul_left, real_inner_smul_left]
    rw [inner_sub_right] at h
    nlinarith
  have hgap : ∀ b i, ∀ z' ∈ P.ext, z' ≠ tgt b i →
      ⟪(D b).inst.fstar (xs i.castSucc), tgt b i⟫_ℝ + ζ * rho P ≤
        ⟪(D b).inst.fstar (xs i.castSucc), z'⟫_ℝ := by
    intro b i z' hz' hne
    rw [hf_cs]
    simp only [tgt] at hne ⊢
    split_ifs with hb
    · rw [if_pos hb] at hne; exact aux _ _ _ (hu2 i z' hz' hne)
    · rw [if_neg hb] at hne; exact aux _ _ _ (hu2' i z' hz' hne)
  have hopt : ∀ b i, tgt b i ∈ Zstar P (D b).inst (xs i.castSucc) ∧
      optVal P (D b).inst (xs i.castSucc) = ⟪(D b).inst.fstar (xs i.castSucc), tgt b i⟫_ℝ ∧
      ζ * rho P ≤ gap P (D b).inst (xs i.castSucc) := by
    intro b i
    obtain ⟨h1, h2, h3⟩ := t7_opt_facts P (D b).inst (xs i.castSucc) (tgt b i) (htgt_ext b i)
      (ζ * rho P) (mul_pos hζ0 hρ) (hgap b i)
    exact ⟨h1, h2, h3 (hoth b i)⟩
  have hzero : ∀ b x, t7idx xs x = Fin.last k →
      Zstar P (D b).inst x = P.Z ∧ gap P (D b).inst x = 0 ∧ optVal P (D b).inst x = 0 :=
    fun b x h => t7_zero_facts P _ x (hf_last b x h)
  -- the guess of the algorithm at the `i`-th informative point
  let G : Fin k → (Fin n → Fin (k+1) × Bool) → Vec d := fun i a =>
    alg (fun t => (xs (a t).1, t7y ζ u u' (a t).1 (a t).2)) (xs i.castSucc)
  let W : (Fin k → Bool) → (Fin n → Fin (k+1) × Bool) → ℝ := fun b a =>
    ∏ t, t7m k q (a t).1 * t7r ζ b (a t).1 (a t).2
  have hW : ∀ b a, 0 ≤ W b a := fun b a =>
    Finset.prod_nonneg fun t _ => mul_nonneg (t7m_nonneg hq hkq _) (t7r_nonneg hζ0.le hζ1 _ _ _)
  -- regret of each instance
  have hreg : ∀ b, ζ * rho P * q *
      ∑ i, ∑ a, W b a * (if G i a = tgt b i then 0 else 1) ≤ regret P (D b).inst n alg := by
    intro b
    rw [T7Data.regret_eq, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [hDm, hDr, hDy, hDx]
    have hin : ∀ i, q * (ζ * rho P * (if G i a = tgt b i then 0 else 1)) ≤
        t7m k q i.castSucc * (⟪(D b).inst.fstar (xs i.castSucc),
          alg (fun t => (xs (a t).1, t7y ζ u u' (a t).1 (a t).2)) (xs i.castSucc)⟫_ℝ -
            optVal P (D b).inst (xs i.castSucc)) := by
      intro i
      rw [t7m_cs, (hopt b i).2.1]
      apply mul_le_mul_of_nonneg_left _ hq
      change ζ * rho P * (if G i a = tgt b i then 0 else 1) ≤
        ⟪(D b).inst.fstar (xs i.castSucc), G i a⟫_ℝ -
          ⟪(D b).inst.fstar (xs i.castSucc), tgt b i⟫_ℝ
      by_cases h : G i a = tgt b i
      · rw [if_pos h, h]; simp
      · rw [if_neg h]
        have := hgap b i (G i a) (hPi _ (halg _) _) h
        linarith
    have hl : t7m k q (Fin.last k) * (⟪(D b).inst.fstar (xs (Fin.last k)),
          alg (fun t => (xs (a t).1, t7y ζ u u' (a t).1 (a t).2)) (xs (Fin.last k))⟫_ℝ -
            optVal P (D b).inst (xs (Fin.last k))) = 0 := by
      have h := t7idx_xs hxs (Fin.last k)
      rw [hf_last b _ h, (hzero b _ h).2.2]
      simp
    rw [Fin.sum_univ_castSucc, hl, add_zero]
    calc ζ * rho P * q * ∑ i, W b a * (if G i a = tgt b i then 0 else 1)
        = W b a * ∑ i, q * (ζ * rho P * (if G i a = tgt b i then 0 else 1)) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ W b a * ∑ i, t7m k q i.castSucc * (⟪(D b).inst.fstar (xs i.castSucc),
          alg (fun t => (xs (a t).1, t7y ζ u u' (a t).1 (a t).2)) (xs i.castSucc)⟫_ℝ -
            optVal P (D b).inst (xs i.castSucc)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hin i) (hW b a)
  -- Assouad
  have hAs : ∀ i, 2 ^ k * (Real.exp (-(8 / 3)) / 2) / 2 ≤
      ∑ b, ∑ a, W b a * (if G i a = tgt b i then 0 else 1) := by
    intro i
    refine t7_assouad i W hW (G i) (fun b => tgt b i) (fun b => ?_) _
      (fun b => t7_pair hq hkq hζ0.le hζ1 ht hnt b i)
    simp only [tgt, Function.update_self]
    cases b i <;> simp [hss, (hss _).symm]
  have htot : ∑ _b : Fin k → Bool, ζ * rho P * (k * q) * (Real.exp (-(8 / 3)) / 4) ≤
      ∑ b, regret P (D b).inst n alg := by
    refine le_trans ?_ (Finset.sum_le_sum fun b _ => hreg b)
    have h1 : ∑ b, ζ * rho P * q * ∑ i, ∑ a, W b a * (if G i a = tgt b i then 0 else 1) =
        ζ * rho P * q * ∑ i, ∑ b, ∑ a, W b a * (if G i a = tgt b i then 0 else 1) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h1]
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hAs i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this ⊢
    have hc : 0 ≤ ζ * rho P * q := by positivity
    have := mul_le_mul_of_nonneg_left this hc
    nlinarith
  obtain ⟨b, -, hb⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty htot
  refine ⟨(D b).inst, ?_, ?_, hb⟩
  · -- an optimal policy in the class
    obtain ⟨π, hπ, hπx⟩ := hpat (Fin.lastCases (motive := fun _ => Bool) true (fun i => b i))
    refine ⟨π, hπ, fun x => ?_⟩
    by_cases hx : x ∈ Set.range xs
    · obtain ⟨j, rfl⟩ := hx
      induction j using Fin.lastCases with
      | last =>
        rw [(hzero b _ (t7idx_xs hxs _)).1]
        exact (hPi π hπ _).1
      | cast i =>
        have : π (xs i.castSucc) = tgt b i := by rw [hπx]; simp [tgt]
        rw [this]
        exact (hopt b i).1
    · rw [(hzero b _ (t7idx_out hx)).1]
      exact (hPi π hπ _).1
  · -- the noise condition
    intro δ hδ
    change (∑ j, ENNReal.ofReal (t7m k q j) • Measure.dirac (xs j))
      {x | 0 < gap P (D b).inst x ∧ gap P (D b).inst x ≤ δ} ≤ _
    rw [t7_sum_dirac_apply, Fin.sum_univ_castSucc]
    have hl : (Set.indicator {x | 0 < gap P (D b).inst x ∧ gap P (D b).inst x ≤ δ} 1
        (xs (Fin.last k)) : ENNReal) = 0 := by
      rw [Set.indicator_of_notMem]
      simp [(hzero b _ (t7idx_xs hxs _)).2.1]
    rw [hl, mul_zero, add_zero]
    by_cases hδ' : δ < ζ * rho P
    · have : ∀ i : Fin k, ENNReal.ofReal (t7m k q i.castSucc) *
          Set.indicator {x | 0 < gap P (D b).inst x ∧ gap P (D b).inst x ≤ δ} 1
            (xs i.castSucc) = 0 := by
        intro i
        rw [Set.indicator_of_notMem, mul_zero]
        simp only [Set.mem_setOf_eq, not_and, not_le]
        intro _
        linarith [(hopt b i).2.2]
      rw [Finset.sum_eq_zero fun i _ => this i]
      exact zero_le
    · push_neg at hδ'
      calc ∑ i : Fin k, ENNReal.ofReal (t7m k q i.castSucc) *
            Set.indicator {x | 0 < gap P (D b).inst x ∧ gap P (D b).inst x ≤ δ} 1
              (xs i.castSucc)
          ≤ ∑ _i : Fin k, ENNReal.ofReal q := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [t7m_cs]
            calc ENNReal.ofReal q * _ ≤ ENNReal.ofReal q * 1 := by
                  gcongr
                  unfold Set.indicator; split_ifs <;> simp
              _ = _ := mul_one _
        _ = ENNReal.ofReal (k * q) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (Nat.cast_nonneg k), ENNReal.ofReal_natCast]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (hnoise δ hδ')

lemma t7_const : 1 / (2 * Real.exp 4) ≤ Real.exp (-(8 / 3)) / 4 := by
  have h1 : Real.exp (-(8 / 3)) = Real.exp (4 / 3) * Real.exp (-4) := by
    rw [← Real.exp_add]; norm_num
  have h2 : 1 / (2 * Real.exp 4) = Real.exp (-4) / 2 := by
    rw [Real.exp_neg]; field_simp
  have h3 : 2 ≤ Real.exp (4 / 3) := by linarith [Real.add_one_le_exp (4 / 3 : ℝ)]
  rw [h1, h2]
  nlinarith [Real.exp_pos (-4)]

theorem solution (α : ℝ) (hα : 0 ≤ α) (p d : ℕ) (P : Polytope d) (Pi : Set (Vec p → Vec d))
    (hPi : ∀ π ∈ Pi, IsPolicy P π) (η : ℕ) (hη : 1 ≤ η) (hsh : NatShatters Pi η)
    (n : ℕ) (hn : (2 : ℝ) ^ (2 + α) * ((η : ℝ) - 1) ≤ n)
    (alg : (Fin n → Vec p × Vec d) → Vec p → Vec d) (halg : ∀ D, alg D ∈ Pi) :
    ∃ I : Instance p d,
      (∃ πs ∈ Pi, ∀ x, πs x ∈ Zstar P I x) ∧
      NoiseCond P I α (P.B / rho P) ∧
      rho P / (2 * Real.exp 4) * (((η : ℝ) - 1) / n) ^ ((1 + α) / (2 + α)) ≤
        regret P I n alg := by
  obtain ⟨xs, s, s', hss, hpat⟩ := hsh
  have hpos2 : (0 : ℝ) < 2 + α := by linarith
  by_cases hmain : 0 < rho P ∧ 2 ≤ η
  · obtain ⟨hρ, hη2⟩ := hmain
    obtain ⟨k, rfl⟩ : ∃ k, η = k + 1 := ⟨η - 1, by omega⟩
    have hk : 1 ≤ k := by omega
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hηk : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    rw [hηk] at hn ⊢
    have h4 : (4 : ℝ) ≤ 2 ^ (2 + α) := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : (2 : ℝ) ≤ 2 + α)
      norm_num at this
      exact this
    have hn4 : (4 : ℝ) ≤ n := by nlinarith
    have hnpos : (0 : ℝ) < n := by linarith
    have hkn : (k : ℝ) / n ≤ 1 := by rw [div_le_one hnpos]; nlinarith
    have hkn0 : (0 : ℝ) < k / n := by positivity
    set ζ : ℝ := ((k : ℝ) / n) ^ (1 / (2 + α)) with hζdef
    have hζ0 : 0 < ζ := Real.rpow_pos_of_pos hkn0 _
    have hζ1 : ζ ≤ 1 := Real.rpow_le_one hkn0.le hkn (by positivity)
    set q : ℝ := ζ ^ α / k with hqdef
    have hkpos : (0 : ℝ) < k := by linarith
    have hq : 0 ≤ q := by positivity
    have hkq : (k : ℝ) * q = ζ ^ α := by rw [hqdef]; field_simp
    have hkq1 : (k : ℝ) * q ≤ 1 := by rw [hkq]; exact Real.rpow_le_one hζ0.le hζ1 hα
    have hz2 : ζ ^ α * ζ ^ 2 = k / n := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hζ0, hζdef, ← Real.rpow_mul hkn0.le]
      rw [show 1 / (2 + α) * (α + ((2 : ℕ) : ℝ)) = 1 by push_cast; field_simp; ring]
      exact Real.rpow_one _
    have hqz : q * ζ ^ 2 = 1 / n := by
      rw [hqdef, div_mul_eq_mul_div, hz2]; field_simp
    have hnt : (n : ℝ) * (q * ζ ^ 2) = 1 := by rw [hqz]; field_simp
    have ht : q * ζ ^ 2 ≤ 1 / 4 := by
      rw [hqz]; exact one_div_le_one_div_of_le (by norm_num) hn4
    have hxs : Function.Injective xs := by
      intro i j hij
      by_contra hne
      obtain ⟨π1, -, h1⟩ := hpat fun _ => true
      obtain ⟨π2, -, h2⟩ := hpat fun l => decide (l ≠ j)
      have e1 := h1 i
      have e2 := h1 j
      have e3 := h2 i
      have e4 := h2 j
      simp only [if_true] at e1 e2
      simp only [ne_eq, hne, not_false_eq_true, decide_true, if_true, not_true_eq_false,
        decide_false, Bool.false_eq_true, if_false] at e3 e4
      rw [hij] at e1 e3
      exact hss j (by rw [← e2, e1, ← e3, e4])
    have hs : ∀ j, s j ∈ P.ext := by
      obtain ⟨π, hπ, h⟩ := hpat fun _ => true
      intro j; have := hPi π hπ (xs j); simpa [h j] using this
    have hs' : ∀ j, s' j ∈ P.ext := by
      obtain ⟨π, hπ, h⟩ := hpat fun _ => false
      intro j; have := hPi π hπ (xs j); simpa [h j] using this
    have hnoise : ∀ δ, ζ * rho P ≤ δ → (k : ℝ) * q ≤ (P.B / rho P * δ / P.B) ^ α := by
      intro δ hδ
      have hB := P.hB
      rw [hkq, show P.B / rho P * δ / P.B = δ / rho P by field_simp]
      exact Real.rpow_le_rpow hζ0.le (by rw [le_div_iff₀ hρ]; linarith) hα
    obtain ⟨I, hI1, hI2, hI3⟩ := t7_main P Pi hPi k n xs hxs s s' hss hs hs' hpat α ζ q hρ hζ0
      hζ1 hq hkq1 ht hnt hnoise alg halg
    refine ⟨I, hI1, hI2, le_trans ?_ hI3⟩
    have hX : ((k : ℝ) / n) ^ ((1 + α) / (2 + α)) = ζ * (k * q) := by
      rw [hkq, ← Real.rpow_one_add' hζ0.le (ne_of_gt (by linarith)), hζdef,
        ← Real.rpow_mul hkn0.le]
      congr 1; field_simp
    rw [hX]
    have hc := t7_const
    have hXn : 0 ≤ ζ * (k * q) := by positivity
    calc rho P / (2 * Real.exp 4) * (ζ * (k * q)) = rho P * (ζ * (k * q)) * (1 / (2 * Real.exp 4)) := by
          ring
      _ ≤ rho P * (ζ * (k * q)) * (Real.exp (-(8 / 3)) / 4) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  · let I0 : Instance p d :=
      { μ := Measure.dirac 0, κ := Kernel.const _ (Measure.dirac 0),
        boundedY := fun x => by simp [Kernel.const_apply, Measure.dirac_apply] }
    have hf : ∀ x, I0.fstar x = 0 := fun x => by
      show ∫ y, y ∂(Kernel.const (Vec p) (Measure.dirac (0 : Vec d)) x) = 0
      rw [Kernel.const_apply, integral_dirac]
    obtain ⟨π, hπ, -⟩ := hpat fun _ => true
    refine ⟨I0, ⟨π, hπ, fun x => ?_⟩, fun δ _ => ?_, ?_⟩
    · rw [(t7_zero_facts P I0 x (hf x)).1]
      exact (hPi π hπ x).1
    · have : {x | 0 < gap P I0 x ∧ gap P I0 x ≤ δ} = ∅ := by
        ext x; simp [(t7_zero_facts P I0 x (hf x)).2.1]
      rw [this, measure_empty]
      exact zero_le
    · have hreg : regret P I0 n alg = 0 := by
        unfold regret
        simp [hf, (t7_zero_facts P I0 _ (hf _)).2.2]
      rw [hreg]
      have hbase : (0 : ℝ) ≤ ((η : ℝ) - 1) / n := by
        have : (1 : ℝ) ≤ η := by exact_mod_cast hη
        positivity
      rcases not_and_or.1 hmain with h | h
      · push_neg at h
        have := Real.rpow_nonneg hbase ((1 + α) / (2 + α))
        have h2 : rho P / (2 * Real.exp 4) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h (by positivity)
        nlinarith
      · have h1 : η = 1 := by omega
        subst h1
        simp only [Nat.cast_one, sub_self, zero_div]
        rw [Real.zero_rpow (ne_of_gt (by positivity)), mul_zero]

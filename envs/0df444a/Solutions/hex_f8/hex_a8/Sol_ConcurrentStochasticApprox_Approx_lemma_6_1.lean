-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T00:42:19.449906+00:00
-- url     : https://prove2.me/submissions/ab9e687c-85aa-4ab3-a78f-3cb647d0e7d2

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx
section p1
variable {n mA mB : ℕ}

lemma stepPMF_apply (H : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (h : List (Stage n mA mB)) (cur : Stage n mA mB) (z : Stage n mA mB) :
    stepPMF H σ τ h cur z =
      ENNReal.ofReal ((H.δ cur.1 cur.2.1 cur.2.2).1 z.1) *
        (ENNReal.ofReal ((σ h z.1).1 z.2.1) * ENNReal.ofReal ((τ h z.1).1 z.2.2)) := by
  obtain ⟨s', a, b⟩ := z
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply, Dist.toPMF, PMF.ofFintype_apply, tsum_fintype]
  rw [Finset.sum_eq_single s']
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro b' _ hb'
        simp [Ne.symm hb']
      · simp
    · intro a' _ ha'
      simp [Finset.sum_eq_zero, Ne.symm ha']
    · simp
  · intro s'' _ hs''
    simp [hs'', Ne.symm hs'']
  · simp

def Fg (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (h : List (Stage n mA mB))
    (g : Stage n mA mB → ℝ) (s' : Fin n) : ℝ :=
  ∑ a, (σ h s').1 a * ∑ b, (τ h s').1 b * g (s', a, b)

lemma Fg_abs (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (h : List (Stage n mA mB))
    (g : Stage n mA mB → ℝ) (hg : ∀ z, |g z| ≤ 1) (s' : Fin n) : |Fg σ τ h g s'| ≤ 1 := by
  unfold Fg
  have inner : ∀ a, |∑ b, (τ h s').1 b * g (s', a, b)| ≤ 1 := by
    intro a
    calc |∑ b, (τ h s').1 b * g (s', a, b)| ≤ ∑ b, |(τ h s').1 b * g (s', a, b)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, (τ h s').1 b := Finset.sum_le_sum fun b _ => by
          rw [abs_mul, abs_of_nonneg ((τ h s').2.1 b)]
          exact mul_le_of_le_one_right ((τ h s').2.1 b) (hg _)
      _ = 1 := (τ h s').2.2
  calc |∑ a, (σ h s').1 a * ∑ b, (τ h s').1 b * g (s', a, b)|
      ≤ ∑ a, |(σ h s').1 a * ∑ b, (τ h s').1 b * g (s', a, b)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (σ h s').1 a := Finset.sum_le_sum fun a _ => by
        rw [abs_mul, abs_of_nonneg ((σ h s').2.1 a)]
        exact mul_le_of_le_one_right ((σ h s').2.1 a) (inner a)
    _ = 1 := (σ h s').2.2

lemma step_int (H : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n mA mB) (g : Stage n mA mB → ℝ) :
    ∫ z, g z ∂(stepKernel H σ τ t y) =
      ∑ s', (H.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2).1 s' * Fg σ τ (histOf y) g s' := by
  have h1 : stepKernel H σ τ t y =
      (stepPMF H σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  rw [h1, PMF.integral_eq_sum]
  simp_rw [stepPMF_apply, smul_eq_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Fintype.sum_prod_type]
  unfold Fg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only []
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ((H.δ _ _ _).2.1 _), ENNReal.toReal_ofReal ((σ _ _).2.1 _), ENNReal.toReal_ofReal ((τ _ _).2.1 _)]
  ring

lemma step_diff (H H' : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n mA mB) (g : Stage n mA mB → ℝ) (hg : ∀ z, |g z| ≤ 1)
    (η : ℝ) (hη : ∀ s a b, ∑ s', |(H.δ s a b).1 s' - (H'.δ s a b).1 s'| ≤ η) :
    |∫ z, g z ∂(stepKernel H σ τ t y) - ∫ z, g z ∂(stepKernel H' σ τ t y)| ≤ η := by
  rw [step_int, step_int, ← Finset.sum_sub_distrib]
  set c := y ⟨t, Finset.mem_Iic.mpr le_rfl⟩
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (hη c.1 c.2.1 c.2.2))
  refine Finset.sum_le_sum fun s' _ => ?_
  rw [← sub_mul, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Fg_abs σ τ _ g hg s')

instance playMeasure_prob' (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB)
    (s : Fin n) : IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

/-- prefix space -/
abbrev Pre (n mA mB t : ℕ) := (i : Finset.Iic t) → Stage n mA mB

def curS {t : ℕ} (y : Pre n mA mB t) : Fin n := (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1

/-- prefixes avoiding T -/
def Aset (T : Finset (Fin n)) (t : ℕ) : Set (Pre n mA mB t) := {y | ∀ i : Finset.Iic t, (y i).1 ∉ T}

/-- extend a prefix -/
def ext1 (t : ℕ) (p : Pre n mA mB t × Stage n mA mB) : Pre n mA mB (t + 1) :=
  fun i => if h : i.1 ≤ t then p.1 ⟨i.1, Finset.mem_Iic.mpr h⟩ else p.2

lemma ext1_meas (t : ℕ) : Measurable (ext1 (n := n) (mA := mA) (mB := mB) t) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold ext1
  by_cases h : i.1 ≤ t
  · simp only [h, dite_true]; fun_prop
  · simp only [h, dite_false]; fun_prop

lemma frestrict_succ (t : ℕ) (ω : Play n mA mB) :
    Preorder.frestrictLe (t + 1) ω = ext1 t (Preorder.frestrictLe t ω, ω (t + 1)) := by
  funext i
  have hi := Finset.mem_Iic.mp i.2
  unfold ext1
  by_cases h : i.1 ≤ t
  · simp [h, Preorder.frestrictLe]
  · have : i.1 = t + 1 := by omega
    simp [h, Preorder.frestrictLe, this]

lemma pair_apply (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (W : Set (Pre n mA mB t × Stage n mA mB)) (hW : MeasurableSet W) :
    playMeasure G σ τ s ((fun x : Play n mA mB => (Preorder.frestrictLe t x, x (t + 1))) ⁻¹' W) =
      ∫⁻ y, stepKernel G σ τ t y (Prod.mk y ⁻¹' W)
        ∂((playMeasure G σ τ s).map (Preorder.frestrictLe t)) := by
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Stage n mA mB)
    (μ₀ := (initPMF σ τ s).toMeasure) (κ := stepKernel G σ τ) (a := t)
  have hg : Measurable (fun x : Play n mA mB => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1))) := by fun_prop
  have hT' : playMeasure G σ τ s = Kernel.trajMeasure (initPMF σ τ s).toMeasure (stepKernel G σ τ) := rfl
  rw [← hT'] at hlem
  rw [← Measure.map_apply hg hW, ← hlem, Measure.compProd_apply hW]


abbrev muL (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ) :
    Measure (Pre n mA mB t) := (playMeasure G σ τ s).map (Preorder.frestrictLe t)

lemma pre_meas {t : ℕ} (U : Set (Pre n mA mB t)) : MeasurableSet U := MeasurableSet.of_discrete

lemma inv_zero (G G' : CSG n mA mB) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) :
    muL G σ τ s 0 = muL G' σ τ s 0 := by
  unfold muL playMeasure Kernel.trajMeasure
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) := by fun_prop
  rw [Measure.map_comp _ _ hf, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.partialTraj_self]

instance muL_prob (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) : IsProbabilityMeasure (muL G σ τ s t) := by
  unfold muL
  exact Measure.isProbabilityMeasure_map (by fun_prop)

lemma decomp (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (g : Pre n mA mB (t + 1) → ℝ) :
    ∫ y, g y ∂(muL G σ τ s (t + 1)) =
      ∫ y, ∫ z, g (ext1 t (y, z)) ∂(stepKernel G σ τ t y) ∂(muL G σ τ s t) := by
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Stage n mA mB)
    (μ₀ := (initPMF σ τ s).toMeasure) (κ := stepKernel G σ τ) (a := t)
  have hT' : playMeasure G σ τ s = Kernel.trajMeasure (initPMF σ τ s).toMeasure (stepKernel G σ τ) := rfl
  rw [← hT'] at hlem
  have hg : Measurable (fun x : Play n mA mB => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1))) := by fun_prop
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) (t + 1)) := by fun_prop
  unfold muL
  rw [integral_map hf.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  have e : ∀ ω : Play n mA mB, g (Preorder.frestrictLe (t + 1) ω) =
      (fun p : Pre n mA mB t × Stage n mA mB => g (ext1 t p))
        (Preorder.frestrictLe t ω, ω (t + 1)) := fun ω => by rw [frestrict_succ]
  simp_rw [e]
  have hm := integral_map (μ := playMeasure G σ τ s) hg.aemeasurable
    (φ := fun x : Play n mA mB => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t x, x (t + 1)))
    (f := fun p : Pre n mA mB t × Stage n mA mB => g (ext1 t p))
    (Measurable.of_discrete).aestronglyMeasurable
  rw [← hm, ← hlem, Measure.integral_compProd (Integrable.of_finite)]

/-- closeness of prefix laws -/
lemma lawclose (G G' : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (η : ℝ) (hη : ∀ s a b, ∑ s', |(G.δ s a b).1 s' - (G'.δ s a b).1 s'| ≤ η) (hη0 : 0 ≤ η) :
    ∀ (t : ℕ) (g : Pre n mA mB t → ℝ), (∀ y, |g y| ≤ 1) →
      |∫ y, g y ∂(muL G σ τ s t) - ∫ y, g y ∂(muL G' σ τ s t)| ≤ t * η := by
  intro t
  induction t with
  | zero =>
    intro g _
    rw [inv_zero G G' σ τ s]; simp
  | succ t ih =>
    intro g hg
    rw [decomp, decomp]
    set hH : Pre n mA mB t → ℝ := fun y => ∫ z, g (ext1 t (y, z)) ∂(stepKernel G σ τ t y) with hHd
    set hH' : Pre n mA mB t → ℝ := fun y => ∫ z, g (ext1 t (y, z)) ∂(stepKernel G' σ τ t y) with hHd'
    have hb' : ∀ y, |hH' y| ≤ 1 := by
      intro y
      have := norm_integral_le_of_norm_le_const (μ := stepKernel G' σ τ t y)
        (f := fun z => g (ext1 t (y, z))) (C := 1) (Filter.Eventually.of_forall fun z => by
          simpa using hg _)
      simpa using this
    have hdiff : ∀ y, |hH y - hH' y| ≤ η := fun y =>
      step_diff G G' σ τ t y (fun z => g (ext1 t (y, z))) (fun z => hg _) η hη
    have h1 : |∫ y, hH y ∂(muL G σ τ s t) - ∫ y, hH' y ∂(muL G σ τ s t)| ≤ η := by
      rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
      have := norm_integral_le_of_norm_le_const (μ := muL G σ τ s t) (f := fun y => hH y - hH' y)
        (C := η) (Filter.Eventually.of_forall fun y => by simpa using hdiff y)
      simpa using this
    have h2 := ih hH' hb'
    calc |∫ y, hH y ∂(muL G σ τ s t) - ∫ y, hH' y ∂(muL G' σ τ s t)|
        = |(∫ y, hH y ∂(muL G σ τ s t) - ∫ y, hH' y ∂(muL G σ τ s t)) +
            (∫ y, hH' y ∂(muL G σ τ s t) - ∫ y, hH' y ∂(muL G' σ τ s t))| := by ring_nf
      _ ≤ η + t * η := le_trans (abs_add_le _ _) (add_le_add h1 h2)
      _ = ((t + 1 : ℕ) : ℝ) * η := by push_cast; ring

def rS (r : Reward n mA mB) (z : Stage n mA mB) : ℝ := r z.1 z.2.1 z.2.2

lemma stageE (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (t : ℕ) (φ : Stage n mA mB → ℝ) :
    ∫ ω, φ (ω t) ∂(playMeasure G σ τ s) = ∫ y, φ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t) := by
  unfold muL
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t) := by fun_prop
  rw [integral_map hf.aemeasurable (Measurable.of_discrete).aestronglyMeasurable]
  rfl

lemma stage_close (G G' : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r r' : Reward n mA mB) (hr' : IsReward r')
    (η : ℝ) (hη : ∀ s a b, ∑ s', |(G.δ s a b).1 s' - (G'.δ s a b).1 s'| ≤ η) (hη0 : 0 ≤ η)
    (hηr : ∀ s a b, |r s a b - r' s a b| ≤ η) (t : ℕ) :
    |∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) - ∫ ω, rS r' (ω t) ∂(playMeasure G' σ τ s)| ≤
      ((t + 1 : ℕ) : ℝ) * η := by
  rw [stageE G σ τ s t (rS r), stageE G' σ τ s t (rS r')]
  have h2 := lawclose G G' σ τ s η hη hη0 t
    (fun y => rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)) (fun y => by
      have := hr' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2
      simp only [rS]; rw [abs_of_nonneg this.1]; exact this.2)
  have h1 : |∫ y, rS r (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t) -
      ∫ y, rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t)| ≤ η := by
    rw [← integral_sub (Integrable.of_finite) (Integrable.of_finite)]
    have := norm_integral_le_of_norm_le_const (μ := muL G σ τ s t)
      (f := fun y => rS r (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) - rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩))
      (C := η) (Filter.Eventually.of_forall fun y => by simpa [rS] using hηr _ _ _)
    simpa using this
  calc _ = |(∫ y, rS r (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t) -
        ∫ y, rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t)) +
      (∫ y, rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G σ τ s t) -
        ∫ y, rS r' (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) ∂(muL G' σ τ s t))| := by ring_nf
    _ ≤ η + t * η := le_trans (abs_add_le _ _) (add_le_add h1 h2)
    _ = ((t + 1 : ℕ) : ℝ) * η := by push_cast; ring

lemma disc_expect_gen (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    expect G σ τ s (discObj r lam) =
      (1 - lam) * ∑' t : ℕ, lam ^ t * ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) := by
  set P := playMeasure G σ τ s with hP
  have hm : ∀ t : ℕ, Measurable (fun ω : Play n mA mB => lam ^ t * rS r (ω t)) := fun t => by
    have : Measurable (fun ω : Play n mA mB => rS r (ω t)) :=
      (Measurable.of_discrete (f := rS r)).comp (measurable_pi_apply t)
    exact this.const_mul _
  have hb : ∀ t : ℕ, ∀ ω : Play n mA mB, ‖lam ^ t * rS r (ω t)‖ ≤ lam ^ t := by
    intro t ω
    have h0 := hr (ω t).1 (ω t).2.1 (ω t).2.2
    simp only [rS]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1 t) h0.1)]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) h0.2
  have hint : ∀ t : ℕ, Integrable (fun ω : Play n mA mB => lam ^ t * rS r (ω t)) P := fun t =>
    Integrable.of_bound (hm t).aestronglyMeasurable (lam ^ t) (Filter.Eventually.of_forall (hb t))
  have hsum : Summable fun t : ℕ => ∫ ω, ‖lam ^ t * rS r (ω t)‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun t => integral_nonneg fun ω => norm_nonneg _) (fun t => ?_)
      (summable_geometric_of_lt_one hlam.1 hlam.2)
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun ω => ‖lam ^ t * rS r (ω t)‖)
      (C := lam ^ t) (Filter.Eventually.of_forall fun ω => by rw [norm_norm]; exact hb t ω)
    have hu : (P.real Set.univ) = 1 := by
      haveI : IsProbabilityMeasure P := by rw [hP]; unfold playMeasure; infer_instance
      simp [Measure.real]
    rw [hu, mul_one, Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)] at this
    exact this
  show ∫ ω, (1 - lam) * ∑' t : ℕ, lam ^ t * rS r (ω t) ∂P = _
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hint hsum]
  congr 1
  refine tsum_congr fun t => ?_
  rw [integral_const_mul]

lemma geom_hasSum (lam η : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    HasSum (fun t : ℕ => lam ^ t * ((t + 1 : ℕ) : ℝ) * η) (η / (1 - lam) ^ 2) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := lam) (by
    rw [Real.norm_eq_abs, abs_of_nonneg hlam.1]; exact hlam.2)
  have h2 := hasSum_geometric_of_lt_one hlam.1 hlam.2
  have h3 := (h1.add h2).mul_right η
  have hne : (1 - lam) ≠ 0 := by linarith [hlam.2]
  have hf : (fun t : ℕ => lam ^ t * ((t + 1 : ℕ) : ℝ) * η) = fun i : ℕ => ((i : ℝ) * lam ^ i + lam ^ i) * η := by
    funext t; push_cast; ring
  have hv : η / (1 - lam) ^ 2 = (lam / (1 - lam) ^ 2 + (1 - lam)⁻¹) * η := by
    field_simp; ring
  rw [hf, hv]; exact h3

lemma expect_close (G G' : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r r' : Reward n mA mB) (hr : IsReward r) (hr' : IsReward r') (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1)
    (η : ℝ) (hη : ∀ s a b, ∑ s', |(G.δ s a b).1 s' - (G'.δ s a b).1 s'| ≤ η) (hη0 : 0 ≤ η)
    (hηr : ∀ s a b, |r s a b - r' s a b| ≤ η) :
    |expect G σ τ s (discObj r lam) - expect G' σ τ s (discObj r' lam)| ≤ η / (1 - lam) := by
  rw [disc_expect_gen G σ τ s r hr lam hlam, disc_expect_gen G' σ τ s r' hr' lam hlam]
  have hsm : ∀ (H : CSG n mA mB) (q : Reward n mA mB), IsReward q →
      Summable fun t : ℕ => lam ^ t * ∫ ω, rS q (ω t) ∂(playMeasure H σ τ s) := by
    intro H q hq
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hlam.1 hlam.2) (fun t => ?_)
    have h0 : ∀ ω : Play n mA mB, |rS q (ω t)| ≤ 1 := fun ω => by
      have := hq (ω t).1 (ω t).2.1 (ω t).2.2
      simp only [rS]; rw [abs_of_nonneg this.1]; exact this.2
    have := norm_integral_le_of_norm_le_const (μ := playMeasure H σ τ s) (f := fun ω => rS q (ω t))
      (C := 1) (Filter.Eventually.of_forall fun ω => by simpa using h0 ω)
    have hI : IsProbabilityMeasure (playMeasure H σ τ s) := by unfold playMeasure; infer_instance
    have hu : ((playMeasure H σ τ s).real Set.univ) = 1 := by simp [Measure.real]
    rw [hu, mul_one] at this
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlam.1 t)]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) this
  rw [← mul_sub, abs_mul, abs_of_nonneg (by linarith [hlam.2] : 0 ≤ 1 - lam),
    ← Summable.tsum_sub (hsm G r hr) (hsm G' r' hr')]
  have hbd : ‖∑' t : ℕ, (lam ^ t * ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) -
      lam ^ t * ∫ ω, rS r' (ω t) ∂(playMeasure G' σ τ s))‖ ≤ η / (1 - lam) ^ 2 := by
    refine tsum_of_norm_bounded (geom_hasSum lam η hlam) (fun t => ?_)
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlam.1 t), Real.norm_eq_abs,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (stage_close G G' σ τ s r r' hr' η hη hη0 hηr t)
      (pow_nonneg hlam.1 t)
  have hne : (0 : ℝ) < 1 - lam := by linarith [hlam.2]
  calc (1 - lam) * |∑' t : ℕ, (lam ^ t * ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) -
      lam ^ t * ∫ ω, rS r' (ω t) ∂(playMeasure G' σ τ s))| ≤ (1 - lam) * (η / (1 - lam) ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa using hbd) hne.le
    _ = η / (1 - lam) := by field_simp

lemma expect_bounds (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n)
    (r : Reward n mA mB) (hr : IsReward r) (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    0 ≤ expect G σ τ s (discObj r lam) ∧ expect G σ τ s (discObj r lam) ≤ 1 := by
  rw [disc_expect_gen G σ τ s r hr lam hlam]
  have hI : IsProbabilityMeasure (playMeasure G σ τ s) := by unfold playMeasure; infer_instance
  have hE : ∀ t : ℕ, 0 ≤ ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) ∧
      ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) ≤ 1 := by
    intro t
    refine ⟨integral_nonneg fun ω => (hr _ _ _).1, ?_⟩
    have := norm_integral_le_of_norm_le_const (μ := playMeasure G σ τ s) (f := fun ω => rS r (ω t))
      (C := 1) (Filter.Eventually.of_forall fun ω => by
        have h0 := hr (ω t).1 (ω t).2.1 (ω t).2.2
        simp only [rS]; rw [Real.norm_eq_abs, abs_of_nonneg h0.1]; exact h0.2)
    have hu : ((playMeasure G σ τ s).real Set.univ) = 1 := by simp [Measure.real]
    rw [hu, mul_one] at this
    exact le_trans (le_abs_self _) (by simpa using this)
  have hs : Summable fun t : ℕ => lam ^ t * ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s) :=
    Summable.of_nonneg_of_le (fun t => mul_nonneg (pow_nonneg hlam.1 t) (hE t).1)
      (fun t => mul_le_of_le_one_right (pow_nonneg hlam.1 t) (hE t).2)
      (summable_geometric_of_lt_one hlam.1 hlam.2)
  have hpos : (0 : ℝ) < 1 - lam := by linarith [hlam.2]
  constructor
  · exact mul_nonneg hpos.le (tsum_nonneg fun t => mul_nonneg (pow_nonneg hlam.1 t) (hE t).1)
  · calc (1 - lam) * ∑' t : ℕ, lam ^ t * ∫ ω, rS r (ω t) ∂(playMeasure G σ τ s)
        ≤ (1 - lam) * ∑' t : ℕ, lam ^ t :=
          mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
            (fun t => mul_le_of_le_one_right (pow_nonneg hlam.1 t) (hE t).2) hs
            (summable_geometric_of_lt_one hlam.1 hlam.2)) hpos.le
      _ = 1 := by rw [tsum_geometric_of_lt_one hlam.1 hlam.2]; field_simp

lemma value_close (G G' : CSG n mA mB) (r r' : Reward n mA mB) (hr : IsReward r) (hr' : IsReward r')
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (s : Fin n)
    (η : ℝ) (hη : ∀ s a b, ∑ s', |(G.δ s a b).1 s' - (G'.δ s a b).1 s'| ≤ η) (hη0 : 0 ≤ η)
    (hηr : ∀ s a b, |r s a b - r' s a b| ≤ η) :
    |discValue G r lam s - discValue G' r' lam s| ≤ η / (1 - lam) := by
  have hne1 : Nonempty (Strategy₁ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hA⟩⟩
  have hne2 : Nonempty (Strategy₂ n mA mB) := ⟨fun _ _ => Dist.dirac ⟨0, G.hB⟩⟩
  have hc := fun σ τ => expect_close G G' σ τ s r r' hr hr' lam hlam η hη hη0 hηr
  have hb := fun σ τ => expect_bounds G σ τ s r hr lam hlam
  have hb' := fun σ τ => expect_bounds G' σ τ s r' hr' lam hlam
  have hbdd : ∀ (H : CSG n mA mB) (q : Reward n mA mB), IsReward q → ∀ σ : Strategy₁ n mA mB,
      BddBelow (Set.range fun τ : Strategy₂ n mA mB => expect H σ τ s (discObj q lam)) := fun H q hq σ =>
    ⟨0, by rintro _ ⟨τ, rfl⟩; exact (expect_bounds H σ τ s q hq lam hlam).1⟩
  have hbddS : ∀ (H : CSG n mA mB) (q : Reward n mA mB), IsReward q →
      BddAbove (Set.range fun σ : Strategy₁ n mA mB => ⨅ τ : Strategy₂ n mA mB, expect H σ τ s (discObj q lam)) :=
    fun H q hq => ⟨1, by
      rintro _ ⟨σ, rfl⟩
      obtain ⟨τ⟩ := hne2
      exact le_trans (ciInf_le (hbdd H q hq σ) τ) (expect_bounds H σ τ s q hq lam hlam).2⟩
  -- one-sided bound
  have key : ∀ (H H' : CSG n mA mB) (q q' : Reward n mA mB), IsReward q → IsReward q' →
      (∀ σ τ, expect H σ τ s (discObj q lam) ≤ expect H' σ τ s (discObj q' lam) + η / (1 - lam)) →
      discValue H q lam s ≤ discValue H' q' lam s + η / (1 - lam) := by
    intro H H' q q' hq hq' hle
    unfold discValue value
    refine ciSup_le fun σ => ?_
    have : (⨅ τ : Strategy₂ n mA mB, expect H σ τ s (discObj q lam)) - η / (1 - lam) ≤
        ⨅ τ : Strategy₂ n mA mB, expect H' σ τ s (discObj q' lam) := by
      refine le_ciInf fun τ => ?_
      have := ciInf_le (hbdd H q hq σ) τ
      linarith [hle σ τ]
    have h2 : ⨅ τ : Strategy₂ n mA mB, expect H' σ τ s (discObj q' lam) ≤
        ⨆ σ : Strategy₁ n mA mB, ⨅ τ : Strategy₂ n mA mB, expect H' σ τ s (discObj q' lam) :=
      le_ciSup (hbddS H' q' hq') σ
    linarith
  have habs := fun σ τ => abs_le.mp (hc σ τ)
  have k1 := key G' G r' r hr' hr (fun σ τ => by linarith [(habs σ τ).1])
  have k2 := key G G' r r' hr hr' (fun σ τ => by linarith [(habs σ τ).2])
  rw [abs_le]
  constructor <;> linarith

lemma le_iSup2 {m : ℕ} (f : Fin n → Fin m → ℝ) (s : Fin n) (a : Fin m) :
    f s a ≤ ⨆ s₀ : Fin n, ⨆ a₀ : Fin m, f s₀ a₀ :=
  le_trans (le_ciSup (Set.finite_range _).bddAbove a)
    (le_ciSup (f := fun s₀ : Fin n => ⨆ a₀ : Fin m, f s₀ a₀) (Set.finite_range _).bddAbove s)

theorem main : 
    (∀ {n m : ℕ} (P P' : CSG n m 1) (r r' : Reward n m 1), IsReward r → IsReward r' →
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        ∀ s, |discValue P r lam s - discValue P' r' lam s| ≤
          (⨆ s₀ : Fin n, ⨆ a : Fin m, max |r s₀ a 0 - r' s₀ a 0|
            (∑ s', |(P.δ s₀ a 0).1 s' - (P'.δ s₀ a 0).1 s'|)) / (1 - lam)) ∧
    (∀ {n m : ℕ} (P P' : CSG n 1 m) (r r' : Reward n 1 m), IsReward r → IsReward r' →
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        ∀ s, |discValue P r lam s - discValue P' r' lam s| ≤
          (⨆ s₀ : Fin n, ⨆ b : Fin m, max |r s₀ 0 b - r' s₀ 0 b|
            (∑ s', |(P.δ s₀ 0 b).1 s' - (P'.δ s₀ 0 b).1 s'|)) / (1 - lam)) := by
  constructor
  · intro n m P P' r r' hr hr' lam h0 h1 s
    set η := ⨆ s₀ : Fin n, ⨆ a : Fin m, max |r s₀ a 0 - r' s₀ a 0|
            (∑ s', |(P.δ s₀ a 0).1 s' - (P'.δ s₀ a 0).1 s'|) with hηd
    have ht := le_iSup2 (fun s₀ (a : Fin m) => max |r s₀ a 0 - r' s₀ a 0|
            (∑ s', |(P.δ s₀ a 0).1 s' - (P'.δ s₀ a 0).1 s'|))
    refine value_close P P' r r' hr hr' lam ⟨h0, h1⟩ s η ?_ ?_ ?_
    · intro s₀ a b
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact le_trans (le_max_right _ _) (ht s₀ a)
    · exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (le_trans (le_max_right _ _) (ht ⟨0, P.hN⟩ ⟨0, P.hA⟩))
    · intro s₀ a b
      obtain rfl : b = 0 := Subsingleton.elim _ _
      exact le_trans (le_max_left _ _) (ht s₀ a)
  · intro n m P P' r r' hr hr' lam h0 h1 s
    set η := ⨆ s₀ : Fin n, ⨆ b : Fin m, max |r s₀ 0 b - r' s₀ 0 b|
            (∑ s', |(P.δ s₀ 0 b).1 s' - (P'.δ s₀ 0 b).1 s'|) with hηd
    have ht := le_iSup2 (fun s₀ (b : Fin m) => max |r s₀ 0 b - r' s₀ 0 b|
            (∑ s', |(P.δ s₀ 0 b).1 s' - (P'.δ s₀ 0 b).1 s'|))
    refine value_close P P' r r' hr hr' lam ⟨h0, h1⟩ s η ?_ ?_ ?_
    · intro s₀ a b
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact le_trans (le_max_right _ _) (ht s₀ b)
    · exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (le_trans (le_max_right _ _) (ht ⟨0, P.hN⟩ ⟨0, P.hB⟩))
    · intro s₀ a b
      obtain rfl : a = 0 := Subsingleton.elim _ _
      exact le_trans (le_max_left _ _) (ht s₀ b)

end p1
end ConcurrentStochasticApprox.Approx

theorem solution :
    (∀ {n m : ℕ} (P P' : ConcurrentStochasticApprox.Approx.CSG n m 1)
      (r r' : ConcurrentStochasticApprox.Approx.Reward n m 1),
      ConcurrentStochasticApprox.Approx.IsReward r → ConcurrentStochasticApprox.Approx.IsReward r' →
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        ∀ s, |ConcurrentStochasticApprox.Approx.discValue P r lam s -
              ConcurrentStochasticApprox.Approx.discValue P' r' lam s| ≤
          (⨆ s₀ : Fin n, ⨆ a : Fin m, max |r s₀ a 0 - r' s₀ a 0|
            (∑ s', |(P.δ s₀ a 0).1 s' - (P'.δ s₀ a 0).1 s'|)) / (1 - lam)) ∧
    (∀ {n m : ℕ} (P P' : ConcurrentStochasticApprox.Approx.CSG n 1 m)
      (r r' : ConcurrentStochasticApprox.Approx.Reward n 1 m),
      ConcurrentStochasticApprox.Approx.IsReward r → ConcurrentStochasticApprox.Approx.IsReward r' →
      ∀ lam : ℝ, 0 ≤ lam → lam < 1 →
        ∀ s, |ConcurrentStochasticApprox.Approx.discValue P r lam s -
              ConcurrentStochasticApprox.Approx.discValue P' r' lam s| ≤
          (⨆ s₀ : Fin n, ⨆ b : Fin m, max |r s₀ 0 b - r' s₀ 0 b|
            (∑ s', |(P.δ s₀ 0 b).1 s' - (P'.δ s₀ 0 b).1 s'|)) / (1 - lam)) :=
  ConcurrentStochasticApprox.Approx.main

-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_6_3
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T22:15:23.735628+00:00
-- url     : https://prove2.me/submissions/2a575df2-0374-4353-bed1-58c30abe2c87

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx

/-- transition matrix -/
def mcMat {n : ℕ} (C : CSG n 1 1) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => (C.δ a 0 0).1 b

lemma mcMat_pow_nonneg {n : ℕ} (C : CSG n 1 1) (t : ℕ) (i j : Fin n) : 0 ≤ (mcMat C ^ t) i j := by
  induction t generalizing j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> norm_num
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (ih k) ((C.δ k 0 0).2.1 j)

lemma toPMF_dirac0 : (Dist.dirac (0 : Fin 1)).toPMF = PMF.pure 0 := by
  ext i
  have : i = 0 := Subsingleton.elim _ _
  subst this
  simp [Dist.toPMF, Dist.dirac]

lemma stepPMF_triv {n : ℕ} (C : CSG n 1 1) (h : List (Stage n 1 1)) (cur : Stage n 1 1) :
    stepPMF C (trivial₁ n 1) (trivial₂ n 1) h cur =
      (C.δ cur.1 cur.2.1 cur.2.2).toPMF.map (fun s' => (s', (0 : Fin 1), (0 : Fin 1))) := by
  simp only [stepPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_bind, PMF.pure_map]
  rw [← PMF.bind_pure_comp]; rfl

lemma step_triv {n : ℕ} (C : CSG n 1 1) (t : ℕ)
    (y : (i : Finset.Iic t) → Stage n 1 1) (s' : Fin n) :
    stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y {z | z.1 = s'} =
      ENNReal.ofReal ((C.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 0 0).1 s') := by
  have h1 : stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y =
      (stepPMF C (trivial₁ n 1) (trivial₂ n 1) (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩)).toMeasure := rfl
  rw [h1, stepPMF_triv]
  have hm : MeasurableSet {z : Stage n 1 1 | z.1 = s'} := by
    exact measurableSet_eq_fun measurable_fst measurable_const
  rw [PMF.toMeasure_map_apply _ _ _ (by fun_prop) hm]
  have : (fun s'' : Fin n => ((s'', (0 : Fin 1), (0 : Fin 1)) : Stage n 1 1)) ⁻¹' {z | z.1 = s'} = {s'} := by
    ext x; simp
  rw [this, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  have e1 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 = 0 := Subsingleton.elim _ _
  have e2 : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 = 0 := Subsingleton.elim _ _
  simp [Dist.toPMF, e1, e2]

lemma initPMF_triv {n : ℕ} (s : Fin n) :
    initPMF (trivial₁ n 1) (trivial₂ n 1) s = PMF.pure (s, (0 : Fin 1), (0 : Fin 1)) := by
  simp [initPMF, trivial₁, trivial₂, toPMF_dirac0, PMF.pure_map, PMF.pure_bind]

lemma marg_zero {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω 0).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ 0) s s') := by
  unfold playMeasure Kernel.trajMeasure
  have hm : MeasurableSet {ω : Play n 1 1 | (ω 0).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply 0)) measurable_const
  have e : {ω : Play n 1 1 | (ω 0).1 = s'} =
      (Preorder.frestrictLe 0) ⁻¹' {y | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) 0) := by fun_prop
  have hm2 : MeasurableSet {y : (i : Finset.Iic 0) → Stage n 1 1 | (y ⟨0, Finset.mem_Iic.mpr le_rfl⟩).1 = s'} :=
    measurableSet_eq_fun ((measurable_fst).comp (measurable_pi_apply _)) measurable_const
  rw [e, ← Measure.map_apply hf hm2, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self,
    Measure.id_comp, Measure.map_apply (by fun_prop) hm2, initPMF_triv, PMF.toMeasure_pure]
  rw [Measure.dirac_apply' _ (hm2.preimage (MeasurableEquiv.measurable _))]
  by_cases h : s = s'
  · subst h; simp [Set.indicator, MeasurableEquiv.piUnique]
  · simp [Set.indicator, MeasurableEquiv.piUnique, h]

lemma joint_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) (U : Finset (Fin n)) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      ∑ s'' ∈ U, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  set T := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hT
  have hlem := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => Stage n 1 1)
    (μ₀ := (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure)
    (κ := stepKernel C (trivial₁ n 1) (trivial₂ n 1)) (a := t)
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t) := by fun_prop
  have hg : Measurable (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) := by fun_prop
  have hA : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    have h1 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U} :=
      (Set.toFinite (U : Set (Fin n))).measurableSet.preimage (by fun_prop)
    have h2 : MeasurableSet {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 | p.2.1 = s'} :=
      measurableSet_eq_fun ((measurable_fst).comp measurable_snd) measurable_const
    exact h1.inter h2
  have e : {ω : Play n 1 1 | (ω t).1 ∈ U ∧ (ω (t + 1)).1 = s'} =
      (fun x : Play n 1 1 => (Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t x, x (t + 1))) ⁻¹'
        {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
      (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} := by
    ext ω; simp [Preorder.frestrictLe]
  have hT' : T = Kernel.trajMeasure (initPMF (trivial₁ n 1) (trivial₂ n 1) s).toMeasure
      (stepKernel C (trivial₁ n 1) (trivial₂ n 1)) := rfl
  rw [← hT'] at hlem
  rw [e, ← Measure.map_apply hg hA, ← hlem, Measure.compProd_apply hA]
  have h2 : ∀ y : (i : Finset.Iic t) → Stage n 1 1,
      stepKernel C (trivial₁ n 1) (trivial₂ n 1) t y (Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'}) =
      (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    intro y
    by_cases h : (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = {z | z.1 = s'} := by
        ext z; simp [h]
      rw [this, step_triv]; simp [h]
    · have : Prod.mk y ⁻¹' {p : ((i : Finset.Iic t) → Stage n 1 1) × Stage n 1 1 |
        (p.1 ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 ∈ U ∧ p.2.1 = s'} = ∅ := by
        ext z; simp [h]
      rw [this]; simp [h]
  rw [lintegral_congr h2]
  rw [lintegral_map (by fun_prop) hf]
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have h4 : ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0)
        ((Preorder.frestrictLe (π := fun _ : ℕ => Stage n 1 1) t a ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1) ∂T
      = ∫⁻ (a : ℕ → Stage n 1 1), (fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) ((a t).1) ∂T := rfl
  rw [h4, ← lintegral_map (f := fun s'' : Fin n => if s'' ∈ U then ENNReal.ofReal ((C.δ s'' 0 0).1 s') else 0) (by fun_prop) hs,
    lintegral_fintype]
  have h5 : ∀ s'' : Fin n, (Measure.map (fun a : Play n 1 1 => (a t).1) T) {s''} = T {ω | (ω t).1 = s''} :=
    fun s'' => by rw [Measure.map_apply hs (measurableSet_singleton _)]; rfl
  simp_rw [h5, ite_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

lemma marg_succ {n : ℕ} (C : CSG n 1 1) (s s' : Fin n) (t : ℕ) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω (t + 1)).1 = s'} =
      ∑ s'' : Fin n, ENNReal.ofReal ((C.δ s'' 0 0).1 s') *
        playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s''} := by
  rw [← joint_succ C s s' t Finset.univ]
  congr 1; ext ω; simp

end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx
lemma marg {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (s' : Fin n) :
    playMeasure C (trivial₁ n 1) (trivial₂ n 1) s {ω | (ω t).1 = s'} =
      ENNReal.ofReal ((mcMat C ^ t) s s') := by
  induction t generalizing s' with
  | zero => exact marg_zero C s s'
  | succ t ih =>
    rw [marg_succ]
    simp_rw [ih]
    rw [pow_succ, Matrix.mul_apply, ENNReal.ofReal_sum_of_nonneg
      (fun k _ => mul_nonneg (mcMat_pow_nonneg C t s k) (show 0 ≤ mcMat C k s' from (C.δ k 0 0).2.1 s'))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ENNReal.ofReal_mul (mcMat_pow_nonneg C t s k), mul_comm]
    rfl
end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx

instance dist1_subsingleton : Subsingleton (Dist 1) := by
  refine ⟨fun a b => Subtype.ext (funext fun i => ?_)⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  have ha := a.2.2
  have hb := b.2.2
  simp at ha hb
  rw [ha, hb]

lemma value_triv {n : ℕ} (C : CSG n 1 1) (φ : Play n 1 1 → ℝ) (s : Fin n) :
    value C φ s = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
  have e : ∀ σ τ, expect C σ τ s φ = expect C (trivial₁ n 1) (trivial₂ n 1) s φ := by
    intro σ τ
    rw [Subsingleton.elim σ (trivial₁ n 1), Subsingleton.elim τ (trivial₂ n 1)]
  haveI : Nonempty (Strategy₁ n 1 1) := ⟨trivial₁ n 1⟩
  haveI : Nonempty (Strategy₂ n 1 1) := ⟨trivial₂ n 1⟩
  simp only [value, e, ciInf_const, ciSup_const]

end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx
section abs
variable {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (lam : ℝ)
  (hlam : 0 ≤ lam ∧ lam < 1)

lemma abs_cast_cast (s s' : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.castAdd 2 s') = lam * mcMat C s s' := by
  simp [mcMat, absChain, absRow]

lemma abs_cast_top (s : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.natAdd n 0) = (1 - lam) * r s := by
  simp [mcMat, absChain, absRow]

lemma abs_cast_bot (s : Fin n) :
    mcMat (absChain C r hr lam hlam) (Fin.castAdd 2 s) (Fin.natAdd n 1) = (1 - lam) * (1 - r s) := by
  simp [mcMat, absChain, absRow]

lemma abs_nat_row (j : Fin 2) (k : Fin (n + 2)) :
    mcMat (absChain C r hr lam hlam) (Fin.natAdd n j) k = if k = Fin.natAdd n j then 1 else 0 := by
  simp [mcMat, absChain, Dist.dirac]

lemma abs_pow_cast_cast (t : ℕ) (s s' : Fin n) :
    (mcMat (absChain C r hr lam hlam) ^ t) (Fin.castAdd 2 s) (Fin.castAdd 2 s') =
      lam ^ t * (mcMat C ^ t) s s' := by
  induction t generalizing s' with
  | zero => simp [Matrix.one_apply, Fin.castAdd_inj]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_add, pow_succ (mcMat C), Matrix.mul_apply, Finset.mul_sum]
    have h0 : ∀ j : Fin 2, mcMat (absChain C r hr lam hlam) (Fin.natAdd n j) (Fin.castAdd 2 s') = 0 := by
      intro j; rw [abs_nat_row]; have := s'.isLt; simp [Fin.ext_iff]; omega
    simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, ih, abs_cast_cast]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring

lemma abs_pow_cast_top (t : ℕ) (s : Fin n) :
    (mcMat (absChain C r hr lam hlam) ^ (t + 1)) (Fin.castAdd 2 s) (Fin.natAdd n 0) =
      (mcMat (absChain C r hr lam hlam) ^ t) (Fin.castAdd 2 s) (Fin.natAdd n 0) +
        lam ^ t * (1 - lam) * ∑ k, (mcMat C ^ t) s k * r k := by
  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [abs_pow_cast_cast, abs_cast_top, abs_nat_row]
  simp [Fin.ext_iff, Finset.mul_sum, add_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

lemma abs_pow_row_sum (t : ℕ) (s : Fin n) :
    ∑ s', (mcMat C ^ t) s s' = 1 := by
  induction t with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    have : ∀ k, ∑ j, mcMat C k j = 1 := fun k => (C.δ k 0 0).2.2
    simp [this, ih]
end abs
end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx

instance playMeasure_prob {n : ℕ} (G : CSG n 1 1) (σ : Strategy₁ n 1 1) (τ : Strategy₂ n 1 1) (s : Fin n) :
    IsProbabilityMeasure (playMeasure G σ τ s) := by
  unfold playMeasure; infer_instance

lemma measSet {m : ℕ} (t : ℕ) (U : Set (Fin m)) :
    MeasurableSet {ω : Play m 1 1 | (ω t).1 ∈ U} :=
  (Set.toFinite U).measurableSet.preimage (by fun_prop)

lemma abs_nat_absorbing {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (j : Fin 2) :
    IsAbsorbingState (absChain C r hr lam hlam) (Fin.natAdd n j) := by
  have := abs_nat_row C r hr lam hlam j (Fin.natAdd n j)
  simp only [mcMat, Matrix.of_apply, if_true] at this
  exact this

lemma abs_absorbing {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    IsAbsorbingMC (absChain C r hr lam hlam) := by
  intro s
  set A := absChain C r hr lam hlam with hA
  set E : Set (Play (n + 2) 1 1) := {ω | ∃ t, IsAbsorbingState A (ω t).1} with hE
  have hEm : MeasurableSet E := by
    have : E = ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 ∈ {x | IsAbsorbingState A x}} := by
      ext ω; simp [hE]
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  refine Fin.addCases (fun s0 => ?_) (fun j => ?_) s
  · rw [← prob_compl_eq_zero_iff hEm]
    have hle : ∀ t : ℕ, playMeasure A (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s0) Eᶜ
        ≤ ENNReal.ofReal (lam ^ t) := by
      intro t
      have hsub : Eᶜ ⊆ ⋃ s' : Fin n, {ω : Play (n + 2) 1 1 | (ω t).1 = Fin.castAdd 2 s'} := by
        intro ω hω
        have h1 : ¬ IsAbsorbingState A (ω t).1 := fun h => hω ⟨t, h⟩
        have hc : ∀ x : Fin (n + 2), ¬ IsAbsorbingState A x → ∃ s', x = Fin.castAdd 2 s' := by
          intro x
          refine Fin.addCases (fun s' => fun _ => ⟨s', rfl⟩) (fun j => fun h1 => ?_) x
          exact absurd (abs_nat_absorbing C r hr lam hlam j) h1
        obtain ⟨s', hs'⟩ := hc _ h1
        exact Set.mem_iUnion.2 ⟨s', hs'⟩
      refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans ?_)
      have hm : ∀ s' : Fin n, playMeasure A (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s0)
          {ω : Play (n + 2) 1 1 | (ω t).1 = Fin.castAdd 2 s'} =
          ENNReal.ofReal (lam ^ t * (mcMat C ^ t) s0 s') := by
        intro s'; rw [marg A _ t _, abs_pow_cast_cast]
      simp only [hm]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg (pow_nonneg hlam.1 t) (mcMat_pow_nonneg C t s0 k)),
        ← Finset.mul_sum, abs_pow_row_sum, mul_one]
    refine le_antisymm ?_ bot_le
    exact ge_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hlam.1 hlam.2)
      |>.congr' (Filter.Eventually.of_forall fun _ => rfl) |> fun h => by simpa using h) hle
  · refine le_antisymm prob_le_one ?_
    have h0 := marg A (Fin.natAdd n j) 0 (Fin.natAdd n j)
    have h1 : (mcMat A ^ 0) (Fin.natAdd n j) (Fin.natAdd n j) = 1 := by simp
    rw [h1, ENNReal.ofReal_one] at h0
    rw [← h0]
    refine measure_mono ?_
    intro ω hω
    exact ⟨0, by simp only [Set.mem_ofPred_eq] at hω; rw [hω]; exact abs_nat_absorbing C r hr lam hlam j⟩

end ConcurrentStochasticApprox.Approx

namespace ConcurrentStochasticApprox.Approx

lemma E1 {n : ℕ} (C : CSG n 1 1) (s : Fin n) (t : ℕ) (g : Fin n → ℝ) :
    ∫ ω, g (ω t).1 ∂(playMeasure C (trivial₁ n 1) (trivial₂ n 1) s) =
      ∑ k, (mcMat C ^ t) s k * g k := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hs : Measurable (fun a : Play n 1 1 => (a t).1) := by fun_prop
  have : ∫ ω, g (ω t).1 ∂P = ∫ x, g x ∂(P.map (fun a : Play n 1 1 => (a t).1)) := by
    rw [integral_map hs.aemeasurable (by exact (Measurable.of_discrete).aestronglyMeasurable)]
  rw [this, integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Measure.real, Measure.map_apply hs (measurableSet_singleton _)]
  have h1 : (fun a : Play n 1 1 => (a t).1) ⁻¹' {k} = {ω | (ω t).1 = k} := rfl
  rw [h1, hP, marg, ENNReal.toReal_ofReal (mcMat_pow_nonneg C t s k), smul_eq_mul]

lemma disc_expect {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) (s : Fin n) :
    expect C (trivial₁ n 1) (trivial₂ n 1) s (discObj (mcReward r) lam) =
      (1 - lam) * ∑' t : ℕ, lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
  set P := playMeasure C (trivial₁ n 1) (trivial₂ n 1) s with hP
  have hm : ∀ t : ℕ, Measurable (fun ω : Play n 1 1 => lam ^ t * r (ω t).1) := fun t => by fun_prop
  have hb : ∀ t : ℕ, ∀ ω : Play n 1 1, ‖lam ^ t * r (ω t).1‖ ≤ lam ^ t := by
    intro t ω
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1 t) (hr _).1)]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) (hr _).2
  have hint : ∀ t : ℕ, Integrable (fun ω : Play n 1 1 => lam ^ t * r (ω t).1) P := fun t =>
    Integrable.of_bound (hm t).aestronglyMeasurable (lam ^ t) (Filter.Eventually.of_forall (hb t))
  have hE : ∀ t : ℕ, ∫ ω, lam ^ t * r (ω t).1 ∂P = lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
    intro t; rw [integral_const_mul, E1]
  have hn : ∀ t : ℕ, ∫ ω, ‖lam ^ t * r (ω t).1‖ ∂P = lam ^ t * ∑ k, (mcMat C ^ t) s k * r k := by
    intro t
    rw [← hE t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Real.norm_eq_abs]
    exact abs_of_nonneg (mul_nonneg (pow_nonneg hlam.1 t) (hr _).1)
  have hsum : Summable fun t : ℕ => ∫ ω, ‖lam ^ t * r (ω t).1‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun t => integral_nonneg fun ω => norm_nonneg _) (fun t => ?_)
      (summable_geometric_of_lt_one hlam.1 hlam.2)
    rw [hn t]
    have h1 : ∑ k, (mcMat C ^ t) s k * r k ≤ 1 := by
      calc ∑ k, (mcMat C ^ t) s k * r k ≤ ∑ k, (mcMat C ^ t) s k * 1 :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hr k).2 (mcMat_pow_nonneg C t s k)
        _ = 1 := by simp [abs_pow_row_sum]
    exact mul_le_of_le_one_right (pow_nonneg hlam.1 t) h1
  show ∫ ω, (1 - lam) * ∑' t : ℕ, lam ^ t * r (ω t).1 ∂P = _
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [hE]


variable {n : ℕ} (C : CSG n 1 1) (r : Fin n → ℝ) (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1) (lam : ℝ)
  (hlam : 0 ≤ lam ∧ lam < 1)

lemma abs_top_marg (s : Fin n) (t : ℕ) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
      {ω | (ω t).1 = absTop n} =
    ENNReal.ofReal (∑ k ∈ Finset.range t, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) := by
  rw [marg]
  congr 1
  induction t with
  | zero => have := s.isLt; simp [absTop, Fin.ext_iff, Matrix.one_apply]; omega
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact abs_pow_cast_top C r hr lam hlam t s

lemma abs_top_absorb (t : ℕ) (s : Fin (n + 2)) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) s
      {ω | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} = 0 := by
  have hsub : {ω : Play (n + 2) 1 1 | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} ⊆
      ⋃ s' : {x : Fin (n + 2) // x ≠ absTop n},
        {ω : Play (n + 2) 1 1 | (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2))) ∧ (ω (t + 1)).1 = s'.1} := by
    intro ω hω
    exact Set.mem_iUnion.2 ⟨⟨(ω (t + 1)).1, hω.2⟩, ⟨by simpa using hω.1, rfl⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun s' => ?_)
  rw [joint_succ]
  simp only [Finset.sum_singleton]
  have : ((absChain C r hr lam hlam).δ (absTop n) 0 0).1 s'.1 = 0 := by
    have h := abs_nat_row C r hr lam hlam 0 s'.1
    simp only [mcMat, Matrix.of_apply] at h
    have h3 : s'.1 ≠ Fin.natAdd n 0 := s'.2
    show ((absChain C r hr lam hlam).δ (Fin.natAdd n 0) 0 0).1 s'.1 = 0
    rw [h]
    simp [h3]
  rw [this, ENNReal.ofReal_zero, zero_mul]


include hr hlam

lemma bterm_nonneg (s : Fin n) (k : ℕ) :
    0 ≤ lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j :=
  mul_nonneg (mul_nonneg (pow_nonneg hlam.1 k) (by linarith [hlam.2]))
    (Finset.sum_nonneg fun j _ => mul_nonneg (mcMat_pow_nonneg C k s j) (hr j).1)

lemma bterm_le (s : Fin n) (k : ℕ) :
    lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j ≤ lam ^ k * (1 - lam) := by
  have h1 : ∑ j, (mcMat C ^ k) s j * r j ≤ 1 := by
    calc ∑ j, (mcMat C ^ k) s j * r j ≤ ∑ j, (mcMat C ^ k) s j * 1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hr j).2 (mcMat_pow_nonneg C k s j)
      _ = 1 := by simp [abs_pow_row_sum]
  exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg hlam.1 k) (by linarith [hlam.2])) h1

lemma bterm_summable (s : Fin n) :
    Summable fun k : ℕ => lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j :=
  Summable.of_nonneg_of_le (bterm_nonneg C r hr lam hlam s) (bterm_le C r hr lam hlam s)
    ((summable_geometric_of_lt_one hlam.1 hlam.2).mul_right _)

lemma reach_prob (s : Fin n) :
    playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
      {ω | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} =
    ENNReal.ofReal (∑' k : ℕ, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) := by
  set P := playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
    with hP
  set A : ℕ → Set (Play (n + 2) 1 1) := fun t => {ω | (ω t).1 = absTop n} with hA
  set G : Set (Play (n + 2) 1 1) := {ω | ∀ t, (ω t).1 = absTop n → (ω (t + 1)).1 = absTop n} with hG
  have hAm : ∀ t, MeasurableSet (A t) := fun t => by
    have := measSet (m := n + 2) t {absTop n}
    simpa [hA] using this
  have hGc : P Gᶜ = 0 := by
    have : Gᶜ ⊆ ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 = absTop n ∧ (ω (t + 1)).1 ≠ absTop n} := by
      intro ω hω
      simp only [hG, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
      obtain ⟨t, h1, h2⟩ := hω
      exact Set.mem_iUnion.2 ⟨t, h1, h2⟩
    exact measure_mono_null this (measure_iUnion_null fun t => abs_top_absorb C r hr lam hlam t _)
  have hE : {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} = ⋃ t, A t := by
    ext ω; simp [hA]
  have hmono : Monotone fun t => A t ∩ G := by
    refine monotone_nat_of_le_succ fun t ω hω => ⟨?_, hω.2⟩
    exact hω.2 t hω.1
  have hupper : P (⋃ t, A t) ≤ ⨆ t, P (A t) := by
    calc P (⋃ t, A t) ≤ P ((⋃ t, A t ∩ G) ∪ Gᶜ) := by
          refine measure_mono fun ω hω => ?_
          by_cases h : ω ∈ G
          · left; obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hω
            exact Set.mem_iUnion.2 ⟨t, ht, h⟩
          · right; exact h
      _ ≤ P (⋃ t, A t ∩ G) + P Gᶜ := measure_union_le _ _
      _ = ⨆ t, P (A t ∩ G) := by rw [hGc, add_zero]; exact hmono.measure_iUnion
      _ ≤ ⨆ t, P (A t) := iSup_mono fun t => measure_mono Set.inter_subset_left
  have hlower : ⨆ t, P (A t) ≤ P (⋃ t, A t) := iSup_le fun t => measure_mono (Set.subset_iUnion A t)
  have hAt : ∀ t, P (A t) = ENNReal.ofReal (∑ k ∈ Finset.range t, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j) :=
    fun t => abs_top_marg C r hr lam hlam s t
  have hEq : P (⋃ t, A t) = ⨆ t, P (A t) := le_antisymm hupper hlower
  rw [hE, hEq]
  simp_rw [hAt]
  rw [ENNReal.ofReal_tsum_of_nonneg (bterm_nonneg C r hr lam hlam s) (bterm_summable C r hr lam hlam s),
    ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => bterm_nonneg C r hr lam hlam s k]


lemma reach_value (s : Fin n) :
    reachValue (absChain C r hr lam hlam) {absTop n} (Fin.castAdd 2 s) =
      ∑' k : ℕ, lam ^ k * (1 - lam) * ∑ j, (mcMat C ^ k) s j * r j := by
  unfold reachValue
  rw [value_triv]
  unfold expect
  set P := playMeasure (absChain C r hr lam hlam) (trivial₁ (n + 2) 1) (trivial₂ (n + 2) 1) (Fin.castAdd 2 s)
    with hP
  have hEm : MeasurableSet {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} := by
    have : {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} =
        ⋃ t, {ω : Play (n + 2) 1 1 | (ω t).1 ∈ (({absTop n} : Finset (Fin (n + 2))) : Set (Fin (n + 2)))} := by
      ext ω; simp
    rw [this]
    exact MeasurableSet.iUnion fun t => measSet t _
  have hf : reachObj ({absTop n} : Finset (Fin (n + 2))) =
      Set.indicator {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} 1 := by
    funext ω
    unfold reachObj
    by_cases h : ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))
    · rw [if_pos h, Set.indicator_of_mem (show ω ∈ {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} from h)]
      rfl
    · rw [if_neg h, Set.indicator_of_notMem (show ω ∉ {ω : Play (n + 2) 1 1 | ∃ t, (ω t).1 ∈ ({absTop n} : Finset (Fin (n + 2)))} from h)]
  rw [hf, integral_indicator_one hEm, Measure.real, hP, reach_prob C r hr lam hlam s,
    ENNReal.toReal_ofReal (tsum_nonneg (bterm_nonneg C r hr lam hlam s))]

end ConcurrentStochasticApprox.Approx

theorem solution {n : ℕ} (C : ConcurrentStochasticApprox.Approx.CSG n 1 1) (r : Fin n → ℝ)
    (hr : ∀ s, 0 ≤ r s ∧ r s ≤ 1)
    (lam : ℝ) (hlam : 0 ≤ lam ∧ lam < 1) :
    ConcurrentStochasticApprox.Approx.IsAbsorbingMC (ConcurrentStochasticApprox.Approx.absChain C r hr lam hlam) ∧
    ∀ s : Fin n, ConcurrentStochasticApprox.Approx.discValue C (ConcurrentStochasticApprox.Approx.mcReward r) lam s =
      ConcurrentStochasticApprox.Approx.reachValue (ConcurrentStochasticApprox.Approx.absChain C r hr lam hlam)
        {ConcurrentStochasticApprox.Approx.absTop n} (Fin.castAdd 2 s) := by
  refine ⟨ConcurrentStochasticApprox.Approx.abs_absorbing C r hr lam hlam, fun s => ?_⟩
  rw [ConcurrentStochasticApprox.Approx.reach_value C r hr lam hlam s]
  unfold ConcurrentStochasticApprox.Approx.discValue
  rw [ConcurrentStochasticApprox.Approx.value_triv, ConcurrentStochasticApprox.Approx.disc_expect C r hr lam hlam s,
    ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  ring

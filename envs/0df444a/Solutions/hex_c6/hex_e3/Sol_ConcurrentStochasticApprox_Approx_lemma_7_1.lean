-- Prove2me | solution 1 for ConcurrentStochasticApprox.Approx.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T00:22:43.963705+00:00
-- url     : https://prove2.me/submissions/ccf3de3a-c734-47fe-bf11-d238222f585b

import Mathlib
import Definitions.hex_32.hex_fd.Def_ConcurrentStochasticApprox_Approx_Game
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace ConcurrentStochasticApprox.Approx

section p1
variable {n mA mB : ℕ}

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

/-- kernels agree off T -/
lemma kernel_eq_off (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (t : ℕ) (y : Pre n mA mB t) (hy : curS y ∉ T) :
    stepKernel (targetGame G T) σ τ t y = stepKernel G σ τ t y := by
  have : stepPMF (targetGame G T) σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) =
      stepPMF G σ τ (histOf y) (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩) := by
    unfold stepPMF
    have h2 : (targetGame G T).δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 =
        G.δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
        (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 := by
      simp only [targetGame]; unfold curS at hy; rw [if_neg hy]
    rw [h2]
  show (stepPMF (targetGame G T) σ τ (histOf y) _).toMeasure = (stepPMF G σ τ (histOf y) _).toMeasure
  rw [this]

lemma kernel_stay (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (t : ℕ) (y : Pre n mA mB t) (hy : curS y ∈ T) :
    stepKernel (targetGame G T) σ τ t y {z | z.1 ≠ curS y} = 0 := by
  show (stepPMF (targetGame G T) σ τ (histOf y) _).toMeasure _ = 0
  rw [PMF.toMeasure_apply_eq_zero_iff _ (by
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl)]
  rw [Set.disjoint_left]
  intro z hz hz2
  simp only [stepPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hz
  obtain ⟨s', hs', a, ha, b, hb, rfl⟩ := hz
  have : (targetGame G T).δ (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1
      (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.1 (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).2.2 =
      Dist.dirac (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    simp only [targetGame]; unfold curS at hy; rw [if_pos hy]
  rw [this] at hs'
  have h3 : s' = (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1 := by
    by_contra hne
    have : (Dist.dirac (y ⟨t, Finset.mem_Iic.mpr le_rfl⟩).1).toPMF s' = 0 := by
      simp [Dist.toPMF, Dist.dirac, hne]
    exact (PMF.mem_support_iff _ _).mp hs' this
  exact hz2 (by simpa [curS] using h3)


abbrev muL (G : CSG n mA mB) (σ : Strategy₁ n mA mB) (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ) :
    Measure (Pre n mA mB t) := (playMeasure G σ τ s).map (Preorder.frestrictLe t)

lemma pre_meas {t : ℕ} (U : Set (Pre n mA mB t)) : MeasurableSet U := MeasurableSet.of_discrete

lemma inv_zero (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) :
    muL G σ τ s 0 = muL (targetGame G T) σ τ s 0 := by
  unfold muL playMeasure Kernel.trajMeasure
  have hf : Measurable (Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) 0) := by fun_prop
  rw [Measure.map_comp _ _ hf, Measure.map_comp _ _ hf, Kernel.traj_map_frestrictLe,
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Kernel.partialTraj_self]

lemma inv_step (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ)
    (ih : (muL G σ τ s t).restrict (Aset T t) = (muL (targetGame G T) σ τ s t).restrict (Aset T t)) :
    (muL G σ τ s (t + 1)).restrict (Aset T (t + 1)) =
      (muL (targetGame G T) σ τ s (t + 1)).restrict (Aset T (t + 1)) := by
  have key : ∀ (H : CSG n mA mB) (S : Set (Pre n mA mB (t + 1))),
      (muL H σ τ s (t + 1)).restrict (Aset T (t + 1)) S =
        ∫⁻ y in Aset T t, stepKernel H σ τ t y {z | z.1 ∉ T ∧ ext1 t (y, z) ∈ S} ∂(muL H σ τ s t) := by
    intro H S
    rw [Measure.restrict_apply (pre_meas _), muL, Measure.map_apply (by fun_prop) (pre_meas _)]
    have e : Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) (t + 1) ⁻¹' (S ∩ Aset T (t + 1)) =
        (fun x : Play n mA mB => (Preorder.frestrictLe t x, x (t + 1))) ⁻¹'
          ((ext1 t) ⁻¹' (S ∩ Aset T (t + 1))) := by
      ext ω; simp only [Set.mem_preimage, frestrict_succ]
    rw [e, pair_apply H σ τ s t _ ((ext1_meas t) (pre_meas _))]
    rw [← lintegral_indicator (pre_meas _)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Aset T t
    · simp only [Set.indicator_of_mem hy]
      congr 1; ext z
      simp only [Set.mem_preimage, Set.mem_inter_iff, Aset, Set.mem_setOf_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        have := h2 ⟨t + 1, by simp⟩
        simpa [ext1] using this
      · rintro ⟨h1, h2⟩
        refine ⟨h2, fun i => ?_⟩
        by_cases hi : i.1 ≤ t
        · simp only [ext1, hi, dite_true]; exact hy _
        · have : i.1 = t + 1 := by have := Finset.mem_Iic.mp i.2; omega
          simp only [ext1, hi, dite_false]; exact h1
    · simp only [Set.indicator_of_notMem hy]
      have : Prod.mk y ⁻¹' (ext1 t ⁻¹' (S ∩ Aset T (t + 1))) = ∅ := by
        ext z
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro _ h2
        apply hy
        intro i hi
        have := h2 ⟨i.1, by have := Finset.mem_Iic.mp i.2; exact Finset.mem_Iic.mpr (by omega)⟩
        exact (by simpa [ext1, Finset.mem_Iic.mp i.2] using this : (y i).1 ∉ T) hi
      rw [this]; simp
  ext1 S hS
  rw [key, key]
  have h1 : ∫⁻ y in Aset T t, stepKernel G σ τ t y {z | z.1 ∉ T ∧ ext1 t (y, z) ∈ S} ∂(muL G σ τ s t) =
      ∫⁻ y in Aset T t, stepKernel (targetGame G T) σ τ t y {z | z.1 ∉ T ∧ ext1 t (y, z) ∈ S}
        ∂(muL G σ τ s t) := by
    refine setLIntegral_congr_fun (pre_meas _) fun y hy => ?_
    rw [kernel_eq_off G T σ τ t y (hy ⟨t, Finset.mem_Iic.mpr le_rfl⟩)]
  rw [h1]
  show ∫⁻ y, _ ∂((muL G σ τ s t).restrict (Aset T t)) = ∫⁻ y, _ ∂((muL (targetGame G T) σ τ s t).restrict (Aset T t))
  rw [ih]


lemma inv_all (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ) :
    (muL G σ τ s t).restrict (Aset T t) = (muL (targetGame G T) σ τ s t).restrict (Aset T t) := by
  induction t with
  | zero => rw [inv_zero G T σ τ s]
  | succ t ih => exact inv_step G T σ τ s t ih

def Eset (T : Finset (Fin n)) (t : ℕ) : Set (Play n mA mB) := {ω | ∀ i ≤ t, (ω i).1 ∉ T}

lemma Eset_eq (T : Finset (Fin n)) (t : ℕ) :
    Eset T t = Preorder.frestrictLe (π := fun _ : ℕ => Stage n mA mB) t ⁻¹' (Aset T t) := by
  ext ω
  simp only [Eset, Aset, Set.mem_setOf_eq, Set.mem_preimage, Preorder.frestrictLe]
  constructor
  · intro h i; exact h i.1 (Finset.mem_Iic.mp i.2)
  · intro h i hi; exact h ⟨i, Finset.mem_Iic.mpr hi⟩

lemma Eset_meas (T : Finset (Fin n)) (t : ℕ) : MeasurableSet (Eset (mA := mA) (mB := mB) T t) := by
  rw [Eset_eq]; exact (pre_meas _).preimage (by fun_prop)

lemma E_eq (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ) :
    playMeasure G σ τ s (Eset T t) = playMeasure (targetGame G T) σ τ s (Eset T t) := by
  have h := congrArg (fun m => m Set.univ) (inv_all G T σ τ s t)
  simp only [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h
  rw [Eset_eq]
  rw [muL, Measure.map_apply (by fun_prop) (pre_meas _)] at h
  rw [muL, Measure.map_apply (by fun_prop) (pre_meas _)] at h
  exact h

def hitSet (T : Finset (Fin n)) : Set (Play n mA mB) := {ω | ∃ t, (ω t).1 ∈ T}

lemma hitSet_eq (T : Finset (Fin n)) : hitSet (n := n) (mA := mA) (mB := mB) T = ⋃ t, (Eset T t)ᶜ := by
  ext ω
  simp only [hitSet, Eset, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_compl_iff, not_forall, not_not]
  constructor
  · rintro ⟨t, ht⟩; exact ⟨t, t, le_rfl, ht⟩
  · rintro ⟨t, i, _, hi⟩; exact ⟨i, hi⟩

lemma hitSet_meas (T : Finset (Fin n)) : MeasurableSet (hitSet (n := n) (mA := mA) (mB := mB) T) := by
  rw [hitSet_eq]; exact MeasurableSet.iUnion fun t => (Eset_meas T t).compl

lemma hit_eq (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) :
    playMeasure G σ τ s (hitSet T) = playMeasure (targetGame G T) σ τ s (hitSet T) := by
  have mono : Monotone (fun t => (Eset (n := n) (mA := mA) (mB := mB) T t)ᶜ) := by
    intro a b hab ω hω hb
    exact hω fun i hi => hb i (hi.trans hab)
  have hd : Directed (· ⊆ ·) (fun t => (Eset (n := n) (mA := mA) (mB := mB) T t)ᶜ) :=
    mono.directed_le
  rw [hitSet_eq, Directed.measure_iUnion hd, Directed.measure_iUnion hd]
  refine iSup_congr fun t => ?_
  rw [prob_compl_eq_one_sub (Eset_meas T t), prob_compl_eq_one_sub (Eset_meas T t), E_eq]

lemma absorb_null (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) (t : ℕ) :
    playMeasure (targetGame G T) σ τ s {ω | (ω t).1 ∈ T ∧ (ω (t + 1)).1 ≠ (ω t).1} = 0 := by
  have hc : Measurable (fun p : Pre n mA mB t × Stage n mA mB => curS p.1) := by
    unfold curS; fun_prop
  have hW : MeasurableSet {p : Pre n mA mB t × Stage n mA mB | curS p.1 ∈ T ∧ p.2.1 ≠ curS p.1} :=
    ((Set.toFinite (T : Set (Fin n))).measurableSet.preimage hc).inter
      (measurableSet_eq_fun (measurable_fst.comp measurable_snd) hc).compl
  have e : {ω : Play n mA mB | (ω t).1 ∈ T ∧ (ω (t + 1)).1 ≠ (ω t).1} =
      (fun x : Play n mA mB => (Preorder.frestrictLe t x, x (t + 1))) ⁻¹'
        {p : Pre n mA mB t × Stage n mA mB | curS p.1 ∈ T ∧ p.2.1 ≠ curS p.1} := by
    ext ω; simp [curS, Preorder.frestrictLe]
  rw [e, pair_apply _ σ τ s t _ hW]
  have : ∀ y : Pre n mA mB t, stepKernel (targetGame G T) σ τ t y
      (Prod.mk y ⁻¹' {p : Pre n mA mB t × Stage n mA mB | curS p.1 ∈ T ∧ p.2.1 ≠ curS p.1}) = 0 := by
    intro y
    by_cases hy : curS y ∈ T
    · have : Prod.mk y ⁻¹' {p : Pre n mA mB t × Stage n mA mB | curS p.1 ∈ T ∧ p.2.1 ≠ curS p.1}
          = {z | z.1 ≠ curS y} := by ext z; simp [hy]
      rw [this]; exact kernel_stay G T σ τ t y hy
    · have : Prod.mk y ⁻¹' {p : Pre n mA mB t × Stage n mA mB | curS p.1 ∈ T ∧ p.2.1 ≠ curS p.1}
          = ∅ := by ext z; simp [hy]
      rw [this]; simp
  rw [lintegral_congr this]; simp

lemma absorb_ae (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) :
    ∀ᵐ ω ∂(playMeasure (targetGame G T) σ τ s), ∀ t, (ω t).1 ∈ T → (ω (t + 1)).1 = (ω t).1 := by
  rw [ae_all_iff]
  intro t
  have := absorb_null G T σ τ s t
  rw [measure_eq_zero_iff_ae_notMem] at this
  filter_upwards [this] with ω hω h1
  by_contra h2
  exact hω ⟨h1, h2⟩


lemma reachObj_eq (T : Finset (Fin n)) :
    (reachObj (mA := mA) (mB := mB) T) = (hitSet T).indicator 1 := by
  funext ω
  unfold reachObj
  classical
  by_cases h : ∃ t, (ω t).1 ∈ T
  · simp [h, hitSet]
  · simp [h, hitSet]

lemma limavg_eq (T : Finset (Fin n)) (ω : Play n mA mB)
    (hω : ∀ t, (ω t).1 ∈ T → (ω (t + 1)).1 = (ω t).1) :
    limAvgObj (targetReward T) ω = reachObj T ω := by
  rw [reachObj_eq]
  by_cases h : ω ∈ hitSet T
  · rw [Set.indicator_of_mem h]
    obtain ⟨t0, ht0⟩ := h
    have stay : ∀ t, t0 ≤ t → (ω t).1 ∈ T := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact ht0
      | succ t _ ih => rw [hω t ih]; exact ih
    have hr : ∀ t, 0 ≤ (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 ∧
        (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 ≤ 1 := by
      intro t; unfold targetReward; split_ifs <;> norm_num
    have hup : ∀ k : ℕ, (1 / (k : ℝ)) * ∑ t ∈ Finset.range k,
        (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 ≤ 1 := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have : ∑ t ∈ Finset.range k, (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 ≤ k := by
          calc _ ≤ ∑ t ∈ Finset.range k, (1 : ℝ) := Finset.sum_le_sum fun t _ => (hr t).2
            _ = k := by simp
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        rw [one_div, inv_mul_le_iff₀ hk']; linarith
    have hlow : ∀ k : ℕ, t0 ≤ k → 0 < k → 1 - (t0 : ℝ) / k ≤ (1 / (k : ℝ)) * ∑ t ∈ Finset.range k,
        (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 := by
      intro k hk hk0
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk0
        have h1 : ∑ t ∈ Finset.Ico t0 k, (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2
            = (k - t0 : ℕ) := by
          rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))]
          · simp
          · intro t ht
            have := stay t (Finset.mem_Ico.mp ht).1
            simp [targetReward, this]
        have h2 : ∑ t ∈ Finset.Ico t0 k, (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 ≤
            ∑ t ∈ Finset.range k, (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2) fun t _ _ => (hr t).1
        rw [h1, Nat.cast_sub hk] at h2
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hk']
        have : (1 - (t0 : ℝ) / k) * k = k - t0 := by field_simp
        rw [this]; exact h2
    have ht : Filter.Tendsto (fun k : ℕ => (1 / (k : ℝ)) * ∑ t ∈ Finset.range k,
        (targetReward (mA := mA) (mB := mB) T) (ω t).1 (ω t).2.1 (ω t).2.2) Filter.atTop (nhds 1) := by
      have hl : Filter.Tendsto (fun k : ℕ => 1 - (t0 : ℝ) / k) Filter.atTop (nhds 1) := by
        have := (tendsto_const_nhds (x := (t0 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (t0 + 1)] with k hk using hlow k (by omega) (by omega)
      · exact Filter.Eventually.of_forall hup
    unfold limAvgObj
    exact ht.liminf_eq
  · rw [Set.indicator_of_notMem h]
    have h' : ∀ t, (ω t).1 ∉ T := fun t ht => h ⟨t, ht⟩
    simp [limAvgObj, targetReward, h']

lemma expect_eq (G : CSG n mA mB) (T : Finset (Fin n)) (σ : Strategy₁ n mA mB)
    (τ : Strategy₂ n mA mB) (s : Fin n) :
    expect G σ τ s (reachObj T) = expect (targetGame G T) σ τ s (limAvgObj (targetReward T)) := by
  unfold expect
  have h1 : ∫ ω, limAvgObj (targetReward T) ω ∂(playMeasure (targetGame G T) σ τ s) =
      ∫ ω, reachObj T ω ∂(playMeasure (targetGame G T) σ τ s) := by
    refine integral_congr_ae ?_
    filter_upwards [absorb_ae G T σ τ s] with ω hω using limavg_eq T ω hω
  rw [h1, reachObj_eq, integral_indicator_one (hitSet_meas T), integral_indicator_one (hitSet_meas T),
    Measure.real, Measure.real, hit_eq G T σ τ s]

theorem main {n mA mB : ℕ} (G : CSG n mA mB) (T : Finset (Fin n)) :
    (∀ s, reachValue G T s = limAvgValue (targetGame G T) (targetReward T) s) ∧
    ((∀ s ∈ T, ∀ a b, (G.δ s a b).1 s = 1) → targetGame G T = G) := by
  refine ⟨fun s => ?_, fun h => ?_⟩
  · unfold reachValue limAvgValue value
    simp_rw [expect_eq G T]
  · have hd : ∀ s ∈ T, ∀ a b, G.δ s a b = Dist.dirac s := by
      intro s hs a b
      apply Subtype.ext
      funext j
      simp only [Dist.dirac]
      by_cases hj : j = s
      · subst hj; simpa using h j hs a b
      · simp only [hj, if_false]
        have hsum := (G.δ s a b).2.2
        have hnn := (G.δ s a b).2.1
        have h1 := h s hs a b
        have : ∑ i, (G.δ s a b).1 i = (G.δ s a b).1 s + ∑ i ∈ Finset.univ.erase s, (G.δ s a b).1 i :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ s)).symm
        have h2 : ∑ i ∈ Finset.univ.erase s, (G.δ s a b).1 i = 0 := by linarith
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp h2 j
          (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
        exact this
    cases G with
    | mk δ hA hB hN =>
      simp only [targetGame, CSG.mk.injEq]
      funext s a b
      by_cases hs : s ∈ T
      · rw [if_pos hs]; exact (hd s hs a b).symm
      · rw [if_neg hs]

end p1
end ConcurrentStochasticApprox.Approx

theorem solution {n mA mB : ℕ} (G : ConcurrentStochasticApprox.Approx.CSG n mA mB) (T : Finset (Fin n)) :
    (∀ s, ConcurrentStochasticApprox.Approx.reachValue G T s = ConcurrentStochasticApprox.Approx.limAvgValue (ConcurrentStochasticApprox.Approx.targetGame G T) (ConcurrentStochasticApprox.Approx.targetReward T) s) ∧
    ((∀ s ∈ T, ∀ a b, (G.δ s a b).1 s = 1) → ConcurrentStochasticApprox.Approx.targetGame G T = G) :=
  ConcurrentStochasticApprox.Approx.main G T

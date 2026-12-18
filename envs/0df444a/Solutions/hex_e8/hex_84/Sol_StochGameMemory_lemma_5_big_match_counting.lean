-- Prove2me | solution 1 for StochGameMemory.lemma_5_big_match_counting
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:38:05.592285+00:00
-- url     : https://prove2.me/submissions/7851a0d4-ac80-472a-a8b3-570a1235b1df

import Mathlib
import Definitions.hex_76.hex_91.Def_StochGameMemory_BigMatch
import Definitions.hex_ac.hex_fc.Def_StochGameMemory_Play

open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace InfraAux
lemma comp_integral {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) [IsFiniteMeasure μ]
    (κ : Kernel α β) [IsMarkovKernel κ] (f : β → ℝ) (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp]
  · simp [Kernel.const_apply]
  · rwa [← Measure.comp_eq_comp_const_apply]
lemma pmf_bind_toMeasure {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] (p : PMF α) (g : α → PMF β) :
    (p.bind g).toMeasure = (Kernel.ofFunOfCountable (fun x => (g x).toMeasure)) ∘ₘ p.toMeasure := by
  ext s hs
  rw [PMF.toMeasure_bind_apply _ _ _ hs, Measure.bind_apply hs (Kernel.aemeasurable _),
    lintegral_countable']
  congr 1; funext x
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), mul_comm]
  rfl
lemma int_bdd {β : Type*} [MeasurableSpace β] [Countable β] [MeasurableSingletonClass β]
    (μ : Measure β) [IsFiniteMeasure μ] (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable f).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
lemma abs_integral_le {β : Type*} [MeasurableSpace β] (μ : Measure β) [IsProbabilityMeasure μ]
    (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) : |∫ y, f y ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C)
    (Filter.Eventually.of_forall (fun y => by simpa [Real.norm_eq_abs] using hf y))
  simpa [Real.norm_eq_abs] using this
lemma integral_pmf_bind {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] (p : PMF α) (g : α → PMF β)
    (f : β → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(p.bind g).toMeasure = ∫ x, ∫ y, f y ∂(g x).toMeasure ∂p.toMeasure := by
  have : IsMarkovKernel (Kernel.ofFunOfCountable fun x => (g x).toMeasure) :=
    ⟨fun x => by simp only [Kernel.ofFunOfCountable, Kernel.coe_mk]; infer_instance⟩
  rw [pmf_bind_toMeasure, comp_integral]
  · rfl
  · rw [← pmf_bind_toMeasure]; exact int_bdd _ f C hf
lemma integral_pmf_map {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] (p : PMF α) (g : α → β)
    (f : β → ℝ) :
    ∫ y, f y ∂(p.map g).toMeasure = ∫ x, f (g x) ∂p.toMeasure := by
  rw [← PMF.toMeasure_map (f := g) p (measurable_of_countable g), integral_map
    (measurable_of_countable g).aemeasurable (measurable_of_countable f).aestronglyMeasurable]
lemma integral_pmf_fintype {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]
    (p : PMF α) (f : α → ℝ) : ∫ y, f y ∂p.toMeasure = ∑ a, (p a).toReal * f a := by
  rw [PMF.integral_eq_sum]; rfl
lemma integral_pmf_countable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    (p : PMF α) (f : α → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂p.toMeasure = ∑' a, (p a).toReal * f a := by
  rw [PMF.integral_eq_tsum _ _ (int_bdd _ f C hf)]; rfl
end InfraAux
namespace Infra
open InfraAux
variable {Z Mem I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Countable Mem]
instance isProbabilityMeasure_playMeasure (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) :
    IsProbabilityMeasure (Γ.playMeasure m₁ upd act τ z₁) := by
  unfold StochasticGame.playMeasure; infer_instance
theorem measurable_prefix {β : Type*} [MeasurableSpace β] (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → β) : Measurable F := by
  exact measurable_of_countable F
theorem measurable_stage {β : Type*} [MeasurableSpace β] (F : Stage Z Mem I J → β) :
    Measurable F := by
  exact measurable_of_countable F
theorem histOf_frestrictLe (ω : Play Z Mem I J) (a : ℕ) :
    StochasticGame.histOf (Preorder.frestrictLe a ω) = List.ofFn (fun i : Fin (a + 1) => ω i) := by
  rfl
theorem integral_coord_zero (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ ω, f (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ y, f y ∂(StochasticGame.initPMF m₁ act τ z₁).toMeasure := by
  have hm : (Kernel.trajMeasure (X := fun _ : ℕ => Stage Z Mem I J)
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure (Γ.stepKernel upd act τ)).map
        (Preorder.frestrictLe 0) =
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure.map
        (MeasurableEquiv.piUnique (fun i : Iic 0 => Stage Z Mem I J)).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have e1 : ∫ ω, f (ω 0) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ x, f (x ⟨0, by simp⟩) ∂((Kernel.trajMeasure (X := fun _ : ℕ => Stage Z Mem I J)
      (StochasticGame.initPMF m₁ act τ z₁).toMeasure (Γ.stepKernel upd act τ)).map
        (Preorder.frestrictLe 0)) := by
    rw [integral_map (Preorder.measurable_frestrictLe 0).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [e1, hm, integral_map (MeasurableEquiv.measurable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
  rfl
theorem integral_step (Γ : StochasticGame Z I J) (m₁ : Mem)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (z₁ : Z) (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → Stage Z Mem I J → ℝ) (C : ℝ)
    (hF : ∀ p y, |F p y| ≤ C) :
    ∫ ω, F (Preorder.frestrictLe a ω) (ω (a + 1)) ∂(Γ.playMeasure m₁ upd act τ z₁) =
      ∫ ω, (∫ y, F (Preorder.frestrictLe a ω) y
          ∂(Γ.stepPMF upd act τ (a + 1) (List.ofFn (fun i : Fin (a + 1) => ω i)) (ω a)).toMeasure)
        ∂(Γ.playMeasure m₁ upd act τ z₁) := by
  set P := Γ.playMeasure m₁ upd act τ z₁ with hP
  have hφ : Measurable (fun ω : Play Z Mem I J => (Preorder.frestrictLe a ω, ω (a + 1))) := by
    fun_prop
  have hG : Measurable (Function.uncurry F) := measurable_of_countable _
  have h1 : ∫ ω, F (Preorder.frestrictLe a ω) (ω (a + 1)) ∂P =
      ∫ q, Function.uncurry F q ∂(P.map (fun ω => (Preorder.frestrictLe a ω, ω (a + 1)))) := by
    rw [integral_map hφ.aemeasurable hG.aestronglyMeasurable]; rfl
  rw [h1, hP, StochasticGame.playMeasure,
    ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure, Measure.integral_compProd]
  · rw [integral_map (Preorder.measurable_frestrictLe a).aemeasurable]
    · rfl
    · exact (measurable_of_countable _).aestronglyMeasurable
  · exact int_bdd _ _ C (fun q => hF q.1 q.2)
theorem integral_initPMF (m₁ : Mem) (act : MemStrategy Z I Mem) (τ : P2Strategy Z Mem I J)
    (z₁ : Z) (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(StochasticGame.initPMF m₁ act τ z₁).toMeasure =
      ∑ a, (act 1 z₁ m₁ a).toReal * ∑ b, (τ ([], z₁, m₁) b).toReal * f (Stage.mk z₁ m₁ a b) := by
  letI : MeasurableSpace Z := ⊤
  letI : MeasurableSpace Mem := ⊤
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass Mem := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  unfold StochasticGame.initPMF
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [integral_pmf_map, integral_pmf_fintype]
theorem integral_stepPMF (Γ : StochasticGame Z I J)
    (upd : ℕ → Z → Mem → I → J → Z → PMF Mem) (act : MemStrategy Z I Mem)
    (τ : P2Strategy Z Mem I J) (t : ℕ) (h : List (Stage Z Mem I J)) (cur : Stage Z Mem I J)
    (f : Stage Z Mem I J → ℝ) (C : ℝ) (hf : ∀ y, |f y| ≤ C) :
    ∫ y, f y ∂(Γ.stepPMF upd act τ t h cur).toMeasure =
      ∑ z', (Γ.p cur.z cur.i cur.j z').toReal *
        ∑' m', (upd t cur.z cur.m cur.i cur.j z' m').toReal *
          ∑ a, (act (t + 1) z' m' a).toReal *
            ∑ b, (τ (h, z', m') b).toReal * f (Stage.mk z' m' a b) := by
  letI : MeasurableSpace Z := ⊤
  letI : MeasurableSpace Mem := ⊤
  letI : MeasurableSpace I := ⊤
  letI : MeasurableSpace J := ⊤
  haveI : MeasurableSingletonClass Z := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass Mem := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  haveI : MeasurableSingletonClass J := ⟨fun _ => trivial⟩
  unfold StochasticGame.stepPMF
  have hb1 : ∀ z' m' a, |∫ y, f y ∂((τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ _ _ => abs_integral_le _ f C hf
  have hb2 : ∀ z' m', |∫ y, f y ∂((act (t + 1) z' m').bind fun a =>
      (τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ _ => abs_integral_le _ f C hf
  have hb3 : ∀ z', |∫ y, f y ∂((upd t cur.z cur.m cur.i cur.j z').bind fun m' =>
      (act (t + 1) z' m').bind fun a =>
        (τ (h, z', m')).map fun b => Stage.mk z' m' a b).toMeasure| ≤ C :=
    fun _ => abs_integral_le _ f C hf
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun z' _ => ?_)
  congr 1
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_countable _ _ C (hb2 z')]
  congr 1; funext m'; congr 1
  rw [integral_pmf_bind _ _ f C hf, integral_pmf_fintype]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  congr 1
  rw [integral_pmf_map, integral_pmf_fintype]
theorem integrable_prefix (P : Measure (Play Z Mem I J)) [IsFiniteMeasure P] (a : ℕ)
    (F : ((n : Iic a) → Stage Z Mem I J) → ℝ) (C : ℝ) (hF : ∀ p, |F p| ≤ C) :
    Integrable (fun ω => F (Preorder.frestrictLe a ω)) P := by
  exact Integrable.of_bound ((measurable_of_countable F).comp
    (Preorder.measurable_frestrictLe a)).aestronglyMeasurable C
    (Filter.Eventually.of_forall (fun ω => by simpa [Real.norm_eq_abs] using hF _))
end Infra
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace BMW
theorem pmf_sum_toReal {α : Type*} [Fintype α] (p : PMF α) : ∑ a, (p a).toReal = 1 := by
  have h := p.tsum_coe
  rw [tsum_fintype] at h
  rw [← ENNReal.toReal_sum (fun a _ => p.apply_ne_top a), h]
  simp
theorem pmf_tsum_toReal {α : Type*} [Countable α] (p : PMF α) : ∑' a, (p a).toReal = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a => p.apply_ne_top a), p.tsum_coe]
  simp
theorem sum_BMAct {β : Type*} [AddCommMonoid β] (f : BMAct → β) :
    ∑ a, f a = f .A + f .C := by
  show ∑ a ∈ ({BMAct.A, BMAct.C} : Finset BMAct), f a = _
  rw [Finset.sum_insert (by decide), Finset.sum_singleton]
theorem sum_BMState {β : Type*} [AddCommMonoid β] (f : BMState → β) :
    ∑ z, f z = f .live + (f .abs0 + f .abs1) := by
  show ∑ a ∈ ({BMState.live, BMState.abs0, BMState.abs1} : Finset BMState), f a = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
theorem sum_pure_toReal {α : Type*} [Fintype α] [DecidableEq α] (x : α) (g : α → ℝ) :
    ∑ b, ((PMF.pure x) b).toReal * g b = g x := by
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · simp
theorem abs_sum_pmf_le {α : Type*} [Fintype α] (p : PMF α) (g : α → ℝ) (C : ℝ)
    (hg : ∀ a, |g a| ≤ C) : |∑ a, (p a).toReal * g a| ≤ C := by
  calc |∑ a, (p a).toReal * g a| ≤ ∑ a, |(p a).toReal * g a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a, (p a).toReal * C := by
        apply Finset.sum_le_sum; intro a _
        rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
        exact mul_le_mul_of_nonneg_left (hg a) ENNReal.toReal_nonneg
    _ = C := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
theorem sum_pmf_const {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) :
    ∑ a, (p a).toReal * c = c := by
  rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
variable {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
  (σα : MemStrategy BMState BMAct (Fin M)) (τ : PureMemStrategy M)
noncomputable def qq : ℕ → Fin M → ℝ
  | 0 => fun m => if m = m₁ then 1 else 0
  | k + 1 => fun m' => ∑ m, qq k m * (σα (k + 1) .live m .C).toReal *
      (σm (k + 1) m .C (τ (k + 1) .live m) .live m').toReal
noncomputable def A1 (k : ℕ) : ℝ :=
  ∑ m, qq m₁ σm σα τ k m * (σα (k + 1) .live m .A).toReal * (if τ (k + 1) .live m = 1 then 1 else 0)
noncomputable def A0 (k : ℕ) : ℝ :=
  ∑ m, qq m₁ σm σα τ k m * (σα (k + 1) .live m .A).toReal * (if τ (k + 1) .live m = 1 then 0 else 1)
theorem qq_succ (k : ℕ) (m' : Fin M) : qq m₁ σm σα τ (k + 1) m' = ∑ m, qq m₁ σm σα τ k m *
    (σα (k + 1) .live m .C).toReal * (σm (k + 1) m .C (τ (k + 1) .live m) .live m').toReal := rfl
theorem qq_nonneg (k : ℕ) (m : Fin M) : 0 ≤ qq m₁ σm σα τ k m := by
  induction k generalizing m with
  | zero => simp only [qq]; split_ifs <;> norm_num
  | succ k ih =>
    rw [qq_succ]; exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (mul_nonneg (ih m) ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
theorem A1_nonneg (k : ℕ) : 0 ≤ A1 m₁ σm σα τ k :=
  Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (qq_nonneg _ _ _ _ _ _) ENNReal.toReal_nonneg)
    (by split_ifs <;> norm_num)
theorem A0_nonneg (k : ℕ) : 0 ≤ A0 m₁ σm σα τ k :=
  Finset.sum_nonneg fun m _ => mul_nonneg (mul_nonneg (qq_nonneg _ _ _ _ _ _) ENNReal.toReal_nonneg)
    (by split_ifs <;> norm_num)
theorem conservation (k : ℕ) :
    ∑ m, qq m₁ σm σα τ k m + ∑ s ∈ range k, (A0 m₁ σm σα τ s + A1 m₁ σm σα τ s) = 1 := by
  induction k with
  | zero => simp [qq]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h1 : ∑ m', qq m₁ σm σα τ (k + 1) m' = ∑ m, qq m₁ σm σα τ k m * (σα (k + 1) .live m .C).toReal := by
      simp only [qq_succ]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← Finset.mul_sum, pmf_sum_toReal, mul_one]
    have h2 : A0 m₁ σm σα τ k + A1 m₁ σm σα τ k = ∑ m, qq m₁ σm σα τ k m * (σα (k + 1) .live m .A).toReal := by
      simp only [A0, A1, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> ring
    have h3 : ∀ m, (σα (k + 1) .live m .A).toReal + (σα (k + 1) .live m .C).toReal = 1 := by
      intro m; have := pmf_sum_toReal (σα (k + 1) .live m); rwa [sum_BMAct] at this
    rw [h1, h2]
    have : ∑ m, qq m₁ σm σα τ k m = ∑ m, (qq m₁ σm σα τ k m * (σα (k + 1) .live m .C).toReal +
        qq m₁ σm σα τ k m * (σα (k + 1) .live m .A).toReal) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← mul_add, add_comm, h3, mul_one]
    rw [this]; simp only [Finset.sum_add_distrib]; ring
theorem qq_le_one (k : ℕ) (m : Fin M) : qq m₁ σm σα τ k m ≤ 1 := by
  have h := conservation m₁ σm σα τ k
  have h1 : qq m₁ σm σα τ k m ≤ ∑ m, qq m₁ σm σα τ k m :=
    Finset.single_le_sum (fun m _ => qq_nonneg _ _ _ _ _ m) (Finset.mem_univ m)
  have h2 : 0 ≤ ∑ s ∈ range k, (A0 m₁ σm σα τ s + A1 m₁ σm σα τ s) :=
    Finset.sum_nonneg fun s _ => add_nonneg (A0_nonneg _ _ _ _ _) (A1_nonneg _ _ _ _ _)
  linarith
theorem sum_A0_le_one (k : ℕ) : ∑ s ∈ range k, A0 m₁ σm σα τ s ≤ 1 := by
  have h := conservation m₁ σm σα τ k
  have h1 : 0 ≤ ∑ m, qq m₁ σm σα τ k m := Finset.sum_nonneg fun m _ => qq_nonneg _ _ _ _ _ m
  have h2 : ∑ s ∈ range k, A0 m₁ σm σα τ s ≤ ∑ s ∈ range k, (A0 m₁ σm σα τ s + A1 m₁ σm σα τ s) :=
    Finset.sum_le_sum fun s _ => le_add_of_nonneg_right (A1_nonneg _ _ _ _ _)
  linarith
end BMW
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset
namespace StochGameMemory
namespace BMW
@[simp] theorem mk_z {Z Mem I J : Type*} (z : Z) (m : Mem) (a : I) (b : J) :
    (Stage.mk z m a b).z = z := rfl
@[simp] theorem mk_m {Z Mem I J : Type*} (z : Z) (m : Mem) (a : I) (b : J) :
    (Stage.mk z m a b).m = m := rfl
@[simp] theorem mk_i {Z Mem I J : Type*} (z : Z) (m : Mem) (a : I) (b : J) :
    (Stage.mk z m a b).i = a := rfl
@[simp] theorem mk_j {Z Mem I J : Type*} (z : Z) (m : Mem) (a : I) (b : J) :
    (Stage.mk z m a b).j = b := rfl
theorem stage_eta {Z Mem I J : Type*} (s : Stage Z Mem I J) : s = Stage.mk s.z s.m s.i s.j := rfl
variable {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
  (σα : MemStrategy BMState BMAct (Fin M)) (τ : PureMemStrategy M)
theorem bm_eq (τ' : P2Strategy BMState (Fin M) BMAct (Fin 2)) :
    bmMeasure m₁ σm σα τ' =
      bigMatch.playMeasure m₁ (fun t _ m a b z' => σm t m a b z') σα τ' .live := rfl
theorem toP2_apply (h : List (Stage BMState (Fin M) BMAct (Fin 2))) (z : BMState) (m : Fin M) :
    τ.toP2 (h, z, m) = PMF.pure (τ (h.length + 1) z m) := rfl
theorem live_law (k : ℕ) (f : Stage BMState (Fin M) BMAct (Fin 2) → ℝ) (C : ℝ)
    (hf : ∀ y, |f y| ≤ C) :
    ∫ ω, (if (ω k).z = BMState.live then f (ω k) else 0) ∂(bmMeasure m₁ σm σα τ.toP2) =
      ∑ m, ∑ a, qq m₁ σm σα τ k m * (σα (k + 1) .live m a).toReal *
        f (Stage.mk .live m a (τ (k + 1) .live m)) := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hf (Stage.mk .live m₁ .A 0))
  induction k generalizing f with
  | zero =>
    rw [bm_eq]
    rw [Infra.integral_coord_zero bigMatch m₁ _ σα _ .live
      (fun y => if y.z = .live then f y else 0) C (by intro y; split_ifs; exact hf y; simpa using hC)]
    rw [Infra.integral_initPMF m₁ σα _ .live _ C
      (by intro y; split_ifs; exact hf y; simpa using hC)]
    simp only [toP2_apply, List.length_nil, zero_add, mk_z, if_true, sum_pure_toReal]
    simp only [qq, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single m₁ (by intro b _ hb; simp [hb]) (by simp)]
    simp
  | succ k ih =>
    have hF : ∀ (p : (n : Iic k) → Stage BMState (Fin M) BMAct (Fin 2)) y,
        |(fun _ y => if y.z = BMState.live then f y else 0 : _ → _ → ℝ) p y| ≤ C := by
      intro p y; dsimp only; split_ifs; exact hf y; simpa using hC
    rw [bm_eq]
    refine (Infra.integral_step bigMatch m₁ (fun t _ m a b z' => σm t m a b z') σα τ.toP2 .live k
      _ C hF).trans ?_
    let H : Fin M → Fin 2 → ℝ := fun m b => ∑ m', (σm (k + 1) m .C b .live m').toReal *
        ∑ a, (σα (k + 1 + 1) .live m' a).toReal * f (Stage.mk .live m' a (τ (k + 1 + 1) .live m'))
    have hH : ∀ m b, |H m b| ≤ C := by
      intro m b
      exact abs_sum_pmf_le _ _ C fun m' => abs_sum_pmf_le _ _ C fun a => hf _
    let G' : Stage BMState (Fin M) BMAct (Fin 2) → ℝ := fun cur => if cur.i = .C then H cur.m cur.j else 0
    have hG' : ∀ y, |G' y| ≤ C := by
      intro y; dsimp only [G']; split_ifs; exact hH _ _; simpa using hC
    have hin : ∀ ω : Play BMState (Fin M) BMAct (Fin 2),
        ∫ y, (fun _ y => if y.z = BMState.live then f y else 0 : _ → _ → ℝ)
          (Preorder.frestrictLe k ω) y
          ∂(bigMatch.stepPMF (fun t _ m a b z' => σm t m a b z') σα τ.toP2 (k + 1)
            (List.ofFn (fun i : Fin (k + 1) => ω i)) (ω k)).toMeasure =
        if (ω k).z = BMState.live then G' (ω k) else 0 := by
      intro ω
      rw [Infra.integral_stepPMF bigMatch _ σα τ.toP2 (k + 1) _ (ω k) _ C (by
        intro y; dsimp only; split_ifs; exact hf y; simpa using hC)]
      simp only [toP2_apply, List.length_ofFn, sum_pure_toReal, tsum_fintype]
      rcases hω : ω k with ⟨z, m, a, b⟩
      cases z <;> cases a <;>
        simp [Stage.z, Stage.m, Stage.i, Stage.j, bigMatch, G', H, Stage.mk, -PMF.pure_apply,
          sum_pure_toReal] <;> (try split_ifs) <;> simp_all
    simp_rw [hin]
    rw [← bm_eq, ih G' hG']
    simp only [G', mk_i, mk_m, mk_j, H, sum_BMAct, if_true, reduceCtorEq, if_false, mul_zero, zero_add,
      qq_succ]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m' _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
theorem integrable_coord (P : Measure (Play BMState (Fin M) BMAct (Fin 2))) [IsFiniteMeasure P]
    (k : ℕ) (g : Stage BMState (Fin M) BMAct (Fin 2) → ℝ) (C : ℝ) (hg : ∀ y, |g y| ≤ C) :
    Integrable (fun ω : Play BMState (Fin M) BMAct (Fin 2) => g (ω k)) P :=
  Infra.integrable_prefix P k (fun p => g (p ⟨k, Finset.mem_Iic.mpr le_rfl⟩)) C (fun p => hg _)
instance (τ' : P2Strategy BMState (Fin M) BMAct (Fin 2)) :
    IsProbabilityMeasure (bmMeasure m₁ σm σα τ') := by
  rw [bm_eq]; infer_instance
theorem abs1_law (k : ℕ) :
    ∫ ω, (if (ω k).z = BMState.abs1 then (1 : ℝ) else 0) ∂(bmMeasure m₁ σm σα τ.toP2) =
      ∑ s ∈ range k, A1 m₁ σm σα τ s := by
  induction k with
  | zero =>
    rw [bm_eq, Infra.integral_coord_zero bigMatch m₁ _ σα _ .live
      (fun y : Stage BMState (Fin M) BMAct (Fin 2) => if y.z = .abs1 then (1 : ℝ) else 0) 1
      (by intro y; split_ifs <;> simp)]
    rw [Infra.integral_initPMF m₁ σα _ .live _ 1 (by intro y; split_ifs <;> simp)]
    simp
  | succ k ih =>
    have hF : ∀ (p : (n : Iic k) → Stage BMState (Fin M) BMAct (Fin 2)) y,
        |(fun _ (y : Stage BMState (Fin M) BMAct (Fin 2)) => if y.z = BMState.abs1 then (1 : ℝ) else 0 : _ → _ → ℝ) p y| ≤ 1 := by
      intro p y; dsimp only; split_ifs <;> simp
    rw [bm_eq]
    refine (Infra.integral_step bigMatch m₁ (fun t _ m a b z' => σm t m a b z') σα τ.toP2 .live k
      _ 1 hF).trans ?_
    let g : Stage BMState (Fin M) BMAct (Fin 2) → ℝ :=
      fun cur => if cur.i = .A ∧ cur.j = 1 then 1 else 0
    have hin : ∀ ω : Play BMState (Fin M) BMAct (Fin 2),
        ∫ y, (fun _ (y : Stage BMState (Fin M) BMAct (Fin 2)) => if y.z = BMState.abs1 then (1 : ℝ) else 0 : _ → _ → ℝ)
          (Preorder.frestrictLe k ω) y
          ∂(bigMatch.stepPMF (fun t _ m a b z' => σm t m a b z') σα τ.toP2 (k + 1)
            (List.ofFn (fun i : Fin (k + 1) => ω i)) (ω k)).toMeasure =
        (if (ω k).z = BMState.abs1 then 1 else 0) + (if (ω k).z = BMState.live then g (ω k) else 0) := by
      intro ω
      rw [Infra.integral_stepPMF bigMatch _ σα τ.toP2 (k + 1) _ (ω k) _ 1 (by
        intro y; dsimp only; split_ifs <;> simp)]
      simp only [toP2_apply, List.length_ofFn, sum_pure_toReal, tsum_fintype]
      rcases hω : ω k with ⟨z, m, a, b⟩
      cases z <;> cases a <;>
        simp [Stage.z, Stage.m, Stage.i, Stage.j, bigMatch, g, Stage.mk, -PMF.pure_apply,
          sum_pure_toReal, pmf_sum_toReal] <;> (try split_ifs) <;> (try simp_all [pmf_sum_toReal]) <;>
        fin_cases b <;> simp_all
    simp_rw [hin]
    rw [integral_add (f := fun ω : Play BMState (Fin M) BMAct (Fin 2) =>
        if (ω k).z = BMState.abs1 then (1 : ℝ) else 0)
      (g := fun ω : Play BMState (Fin M) BMAct (Fin 2) => if (ω k).z = BMState.live then g (ω k) else 0)
      (integrable_coord _ k (fun y => if y.z = BMState.abs1 then (1 : ℝ) else 0) 1
        (by intro y; split_ifs <;> simp))
      (integrable_coord _ k (fun y => if y.z = BMState.live then g y else 0) 1
        (by intro y; dsimp only [g]; split_ifs <;> simp))]
    rw [← bm_eq, ih, live_law m₁ σm σα τ k g 1 (by intro y; dsimp only [g]; split_ifs <;> simp)]
    rw [Finset.sum_range_succ]
    congr 1
    simp only [A1, g, sum_BMAct, mk_i, mk_j, true_and, reduceCtorEq, false_and, if_false, mul_zero, add_zero]
theorem stage_formula (k : ℕ) :
    bmStageExp m₁ σm σα τ.toP2 (k + 1) =
      ∑ s ∈ range k, A1 m₁ σm σα τ s +
        ∑ m, ∑ a, qq m₁ σm σα τ k m * (σα (k + 1) .live m a).toReal *
          bigMatch.r .live a (τ (k + 1) .live m) := by
  have hr : ∀ y : Stage BMState (Fin M) BMAct (Fin 2), bigMatch.r y.z y.i y.j =
      (if y.z = BMState.live then bigMatch.r y.z y.i y.j else 0) + (if y.z = BMState.abs1 then 1 else 0) := by
    intro y; rcases y with ⟨z, m, a, b⟩; cases z <;> simp [Stage.z, bigMatch]
  have hrb : ∀ z a b, |bigMatch.r z a b| ≤ 1 := by
    intro z a b; cases z <;> cases a <;> simp [bigMatch] <;> split_ifs <;> simp
  have e : bmStageExp m₁ σm σα τ.toP2 (k + 1) = ∫ ω, ((if (ω k).z = BMState.live then
      bigMatch.r (ω k).z (ω k).i (ω k).j else 0) + (if (ω k).z = BMState.abs1 then (1 : ℝ) else 0))
      ∂(bmMeasure m₁ σm σα τ.toP2) := by
    unfold bmStageExp stagePayoff
    simp only [Nat.add_sub_cancel]
    exact integral_congr_ae (ae_of_all _ fun ω => hr (ω k))
  rw [e, integral_add (f := fun ω : Play BMState (Fin M) BMAct (Fin 2) => if (ω k).z = BMState.live then
      bigMatch.r (ω k).z (ω k).i (ω k).j else 0)
      (g := fun ω : Play BMState (Fin M) BMAct (Fin 2) => if (ω k).z = BMState.abs1 then (1 : ℝ) else 0)
    (integrable_coord _ k (fun y => if y.z = BMState.live then bigMatch.r y.z y.i y.j else 0) 1
      (by intro y; split_ifs; exact hrb _ _ _; simp))
    (integrable_coord _ k (fun y => if y.z = BMState.abs1 then (1:ℝ) else 0) 1 (by intro y; split_ifs <;> simp))]
  rw [abs1_law, live_law m₁ σm σα τ k (fun y => bigMatch.r y.z y.i y.j) 1 (fun y => hrb _ _ _)]
  simp only [mk_z, mk_i, mk_j]
  ring
theorem stage_le (k : ℕ) :
    bmStageExp m₁ σm σα τ.toP2 (k + 1) ≤
      ∑ s ∈ range (k + 1), A1 m₁ σm σα τ s +
        ∑ m, (if τ (k + 1) .live m = 1 then 0 else qq m₁ σm σα τ k m) := by
  rw [stage_formula, Finset.sum_range_succ, add_assoc]
  gcongr
  rw [A1, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hq := qq_nonneg m₁ σm σα τ k m
  have hA := (ENNReal.toReal_nonneg : 0 ≤ (σα (k + 1) .live m .A).toReal)
  have hC1 : (σα (k + 1) .live m .A).toReal + (σα (k + 1) .live m .C).toReal = 1 := by
    have := pmf_sum_toReal (σα (k + 1) .live m); rwa [sum_BMAct] at this
  have hCn := (ENNReal.toReal_nonneg : 0 ≤ (σα (k + 1) .live m .C).toReal)
  rw [sum_BMAct]
  rcases Fin.exists_fin_two.mp ⟨τ (k + 1) .live m, rfl⟩ with h | h <;> rw [h] <;>
    simp [bigMatch] <;> nlinarith
end BMW
end StochGameMemory


open MeasureTheory ProbabilityTheory Finset Filter Topology
namespace StochGameMemory
namespace BMW
open Classical
variable {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
  (σα : MemStrategy BMState BMAct (Fin M))
noncomputable def τS (S : Set (ℕ × Fin M)) : PureMemStrategy M :=
  fun t _ m => if (t, m) ∈ S then 1 else 0
theorem τS_eq_one (S : Set (ℕ × Fin M)) (t : ℕ) (z : BMState) (m : Fin M) :
    τS S t z m = 1 ↔ (t, m) ∈ S := by
  classical
  unfold τS; split_ifs with h <;> simp [h]
noncomputable def wA (t : ℕ) (m : Fin M) : ℝ := (σα t .live m .A).toReal
def Bnd (S : Set (ℕ × Fin M)) (c : ℝ) : Prop :=
  ∀ N, ∑ k ∈ range N, ∑ m, (if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) ≤ c
theorem A1_le (S : Set (ℕ × Fin M)) (k : ℕ) :
    A1 m₁ σm σα (τS S) k ≤ ∑ m, (if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) := by
  unfold A1
  refine Finset.sum_le_sum fun m _ => ?_
  have hq := qq_nonneg m₁ σm σα (τS S) k m
  have hq1 := qq_le_one m₁ σm σα (τS S) k m
  have hw : 0 ≤ wA σα (k + 1) m := ENNReal.toReal_nonneg
  by_cases h : (k + 1, m) ∈ S
  · rw [if_pos ((τS_eq_one S _ _ _).mpr h), if_pos h, mul_one]
    exact mul_le_of_le_one_left hw hq1
  · rw [if_neg (by rw [τS_eq_one]; exact h), if_neg h, mul_zero]
theorem A0_ge (S : Set (ℕ × Fin M)) (k : ℕ) (m : Fin M) (hm : (k + 1, m) ∉ S) :
    qq m₁ σm σα (τS S) k m * wA σα (k + 1) m ≤ A0 m₁ σm σα (τS S) k := by
  unfold A0
  have := Finset.single_le_sum (f := fun m => qq m₁ σm σα (τS S) k m * (σα (k + 1) .live m .A).toReal *
      (if τS S (k + 1) .live m = 1 then 0 else 1))
    (fun m _ => mul_nonneg (mul_nonneg (qq_nonneg _ _ _ _ _ _) ENNReal.toReal_nonneg)
      (by split_ifs <;> norm_num)) (Finset.mem_univ m)
  simp only [if_neg (show ¬ τS S (k + 1) .live m = 1 by rw [τS_eq_one]; exact hm), mul_one] at this
  exact this
theorem summable_A0 (τ : PureMemStrategy M) : Summable (A0 m₁ σm σα τ) :=
  summable_of_sum_range_le (fun k => A0_nonneg _ _ _ _ _) (fun n => sum_A0_le_one _ _ _ _ n)
theorem step_ex (δ : ℝ) (hδ : 0 < δ) (S : Set (ℕ × Fin M)) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < δ / 3)
    (hB : Bnd σα S c) :
    ∃ S' : Set (ℕ × Fin M), ∃ c' : ℝ, ∃ n : ℕ, S ⊆ S' ∧ 0 ≤ c' ∧ c' < δ / 3 ∧ Bnd σα S' c' ∧
      1 ≤ n ∧ ∀ t, n ≤ t → δ ≤ bmStageExp m₁ σm σα (τS S).toP2 t →
        ∃ m, (t, m) ∈ S' ∧ (t, m) ∉ S := by
  classical
  have hM : 0 < M := Fin.pos m₁
  set c₀ : ℝ := δ / (3 * M) with hc₀
  have hc₀pos : 0 < c₀ := by positivity
  set τ := τS S
  have key : ∀ k, δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1) →
      ∃ m, (k + 1, m) ∉ S ∧ c₀ ≤ qq m₁ σm σα τ k m := by
    intro k hk
    by_contra hcon
    push Not at hcon
    have h1 := stage_le m₁ σm σα τ k
    have h2 : ∑ s ∈ range (k + 1), A1 m₁ σm σα τ s ≤ c := by
      calc _ ≤ ∑ s ∈ range (k + 1), ∑ m, (if (s + 1, m) ∈ S then wA σα (s + 1) m else 0) :=
            Finset.sum_le_sum fun s _ => A1_le m₁ σm σα S s
        _ ≤ c := hB (k + 1)
    have h3 : ∑ m, (if τ (k + 1) .live m = 1 then 0 else qq m₁ σm σα τ k m) ≤ ∑ _m : Fin M, c₀ := by
      refine Finset.sum_le_sum fun m _ => ?_
      split_ifs with h
      · exact hc₀pos.le
      · exact (hcon m (by rw [τS_eq_one] at h; exact h)).le
    have h4 : ∑ _m : Fin M, c₀ = δ / 3 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc₀]
      field_simp
    linarith
  let mt : ℕ → Fin M := fun k =>
    if h : δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1) then (key k h).choose else m₁
  have hmt : ∀ k (h : δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1)),
      (k + 1, mt k) ∉ S ∧ c₀ ≤ qq m₁ σm σα τ k (mt k) := by
    intro k h; simp only [mt, dif_pos h]; exact (key k h).choose_spec
  set η : ℝ := c₀ * (δ / 3 - c) / 2 with hη
  have hηpos : 0 < η := by have : 0 < δ / 3 - c := by linarith
                           positivity
  have hsum := summable_A0 m₁ σm σα τ
  have htend := hsum.hasSum.tendsto_sum_nat
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp htend) η hηpos
  have htail : ∀ N, ∑ k ∈ range N, (if n ≤ k then A0 m₁ σm σα τ k else 0) ≤ η := by
    intro N
    have hle : ∀ N', ∑ k ∈ range N', A0 m₁ σm σα τ k ≤ ∑' k, A0 m₁ σm σα τ k :=
      fun N' => hsum.sum_le_tsum _ (fun k _ => A0_nonneg _ _ _ _ k)
    have hn' := hn n le_rfl
    rw [Real.dist_eq, abs_lt] at hn'
    rcases le_total N n with hNn | hNn
    · rw [Finset.sum_eq_zero]; exact hηpos.le
      intro k hk; rw [if_neg]; have := Finset.mem_range.mp hk; omega
    · have hsplit : ∑ k ∈ range N, (if n ≤ k then A0 m₁ σm σα τ k else 0) =
          ∑ k ∈ range N, A0 m₁ σm σα τ k - ∑ k ∈ range n, A0 m₁ σm σα τ k := by
        rw [← Finset.sum_range_add_sum_Ico _ hNn]
        rw [Finset.sum_range_add_sum_Ico _ hNn] 
        have e1 : ∑ k ∈ range N, (if n ≤ k then A0 m₁ σm σα τ k else 0) =
            ∑ k ∈ range n, (if n ≤ k then A0 m₁ σm σα τ k else 0) +
              ∑ k ∈ Ico n N, (if n ≤ k then A0 m₁ σm σα τ k else 0) :=
          (Finset.sum_range_add_sum_Ico _ hNn).symm
        have e2 : ∑ k ∈ range N, A0 m₁ σm σα τ k =
            ∑ k ∈ range n, A0 m₁ σm σα τ k + ∑ k ∈ Ico n N, A0 m₁ σm σα τ k :=
          (Finset.sum_range_add_sum_Ico _ hNn).symm
        rw [e1, e2]
        have e3 : ∑ k ∈ range n, (if n ≤ k then A0 m₁ σm σα τ k else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by rw [if_neg]; have := Finset.mem_range.mp hk; omega
        have e4 : ∑ k ∈ Ico n N, (if n ≤ k then A0 m₁ σm σα τ k else 0) =
            ∑ k ∈ Ico n N, A0 m₁ σm σα τ k :=
          Finset.sum_congr rfl fun k hk => by rw [if_pos (Finset.mem_Ico.mp hk).1]
        rw [e3, e4]; ring
      rw [hsplit]
      linarith [hle N]
  obtain ⟨S', hS'⟩ : ∃ S' : Set (ℕ × Fin M),
      S' = S ∪ {p | ∃ k, n ≤ k ∧ δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1) ∧ p = (k + 1, mt k)} :=
    ⟨_, rfl⟩
  refine ⟨S', c + (δ / 3 - c) / 2, n + 1, hS' ▸ Set.subset_union_left, by linarith, by linarith,
    ?_, by omega, ?_⟩
  · 
    intro N
    have hpt : ∀ k, ∑ m, (if (k + 1, m) ∈ S' then wA σα (k + 1) m else 0) ≤
        ∑ m, (if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) +
          (if n ≤ k then A0 m₁ σm σα τ k else 0) / c₀ := by
      intro k
      have hextra : ∑ m, (if (k + 1, m) ∈ S' then wA σα (k + 1) m else 0) ≤
          ∑ m, ((if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) +
            (if n ≤ k ∧ δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1) ∧ m = mt k then wA σα (k + 1) m else 0)) := by
        refine Finset.sum_le_sum fun m _ => ?_
        have hw : 0 ≤ wA σα (k + 1) m := ENNReal.toReal_nonneg
        by_cases h1 : (k + 1, m) ∈ S
        · rw [if_pos (by rw [hS']; exact Or.inl h1), if_pos h1]; split_ifs <;> linarith
        · rw [if_neg h1, zero_add]
          split_ifs with h2 h3 h3
          · exact le_rfl
          · exfalso; rw [hS'] at h2; rcases h2 with h2 | ⟨k', hk', hb, he⟩
            · exact h1 h2
            · simp only [Prod.mk.injEq] at he
              have : k = k' := by omega
              subst this; exact h3 ⟨hk', hb, he.2⟩
          · exact hw
          · exact le_rfl
      refine hextra.trans ?_
      rw [Finset.sum_add_distrib]
      gcongr
      by_cases hk : n ≤ k ∧ δ ≤ bmStageExp m₁ σm σα τ.toP2 (k + 1)
      · rw [Finset.sum_eq_single (mt k)]
        · rw [if_pos ⟨hk.1, hk.2, rfl⟩, if_pos hk.1, le_div_iff₀ hc₀pos]
          have := A0_ge m₁ σm σα S k (mt k) (hmt k hk.2).1
          have hw : 0 ≤ wA σα (k + 1) (mt k) := ENNReal.toReal_nonneg
          nlinarith [(hmt k hk.2).2]
        · intro m _ hm; rw [if_neg]; exact fun h => hm h.2.2
        · simp
      · rw [Finset.sum_eq_zero]
        · exact div_nonneg (by split_ifs; exact A0_nonneg _ _ _ _ _; exact le_rfl) hc₀pos.le
        · intro m _; rw [if_neg]; exact fun h => hk ⟨h.1, h.2.1⟩
    calc _ ≤ ∑ k ∈ range N, (∑ m, (if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) +
          (if n ≤ k then A0 m₁ σm σα τ k else 0) / c₀) := Finset.sum_le_sum fun k _ => hpt k
      _ = ∑ k ∈ range N, ∑ m, (if (k + 1, m) ∈ S then wA σα (k + 1) m else 0) +
          (∑ k ∈ range N, (if n ≤ k then A0 m₁ σm σα τ k else 0)) / c₀ := by
          rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ c + η / c₀ := by
          gcongr
          · exact hB N
          · exact htail N
      _ = c + (δ / 3 - c) / 2 := by rw [hη]; field_simp
  · intro t ht hbad
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    refine ⟨mt k, by rw [hS']; exact Or.inr ⟨k, by omega, hbad, rfl⟩, (hmt k hbad).1⟩
theorem lemma5_main (δ : ℝ) (hδ : 0 < δ) :
    ∃ (τs : ℕ → PureMemStrategy M) (ns : ℕ → ℕ), (∀ i, 0 < ns i) ∧
      ∀ t : ℕ, 1 ≤ t →
        {i : ℕ | ns i ≤ t ∧ δ ≤ bmStageExp m₁ σm σα (τs i).toP2 t}.encard ≤ (M + 1 : ℕ∞) := by
  have hstep : ∀ x : {p : Set (ℕ × Fin M) × ℝ // 0 ≤ p.2 ∧ p.2 < δ / 3 ∧ Bnd σα p.1 p.2},
      ∃ y : {p : Set (ℕ × Fin M) × ℝ // 0 ≤ p.2 ∧ p.2 < δ / 3 ∧ Bnd σα p.1 p.2}, ∃ n : ℕ,
        x.1.1 ⊆ y.1.1 ∧ 1 ≤ n ∧ ∀ t, n ≤ t → δ ≤ bmStageExp m₁ σm σα (τS x.1.1).toP2 t →
          ∃ m, (t, m) ∈ y.1.1 ∧ (t, m) ∉ x.1.1 := by
    intro x
    obtain ⟨S', c', n, h1, h2, h3, h4, h5, h6⟩ :=
      step_ex m₁ σm σα δ hδ x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2
    exact ⟨⟨(S', c'), h2, h3, h4⟩, n, h1, h5, h6⟩
  choose next nn hsub hn1 hgrow using hstep
  let x0 : {p : Set (ℕ × Fin M) × ℝ // 0 ≤ p.2 ∧ p.2 < δ / 3 ∧ Bnd σα p.1 p.2} :=
    ⟨(∅, 0), le_rfl, by positivity, fun N => by simp⟩
  let sq : ℕ → {p : Set (ℕ × Fin M) × ℝ // 0 ≤ p.2 ∧ p.2 < δ / 3 ∧ Bnd σα p.1 p.2} :=
    fun i => next^[i] x0
  have hsq : ∀ i, sq (i + 1) = next (sq i) := fun i => Function.iterate_succ_apply' next i x0
  have mono : Monotone (fun i => (sq i).1.1) :=
    monotone_nat_of_le_succ fun i => by
      show (sq i).1.1 ⊆ (sq (i + 1)).1.1
      rw [hsq]; exact hsub _
  refine ⟨fun i => τS (sq i).1.1, fun i => nn (sq i), fun i => hn1 _, ?_⟩
  intro t _
  set A := {i : ℕ | nn (sq i) ≤ t ∧ δ ≤ bmStageExp m₁ σm σα (τS (sq i).1.1).toP2 t} with hA
  let f : ℕ → Fin M := fun i => if h : i ∈ A then (hgrow (sq i) t h.1 h.2).choose else m₁
  have hf : ∀ i ∈ A, (t, f i) ∈ (sq (i + 1)).1.1 ∧ (t, f i) ∉ (sq i).1.1 := by
    intro i hi
    simp only [f, dif_pos hi]
    rw [hsq]; exact (hgrow (sq i) t hi.1 hi.2).choose_spec
  have hinj : Set.InjOn f A := by
    intro i hi j hj hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hf j hj).2 (hij ▸ mono (Nat.succ_le_of_lt h) (hf i hi).1)
    · exact (hf i hi).2 (hij ▸ mono (Nat.succ_le_of_lt h) (hf j hj).1)
  calc A.encard = (f '' A).encard := (hinj.encard_image).symm
    _ ≤ (Set.univ : Set (Fin M)).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = (M : ℕ∞) := by simp
    _ ≤ (M + 1 : ℕ∞) := by exact_mod_cast Nat.le_succ M
end BMW
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter
open StochGameMemory
theorem solution
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    ∃ (τs : ℕ → PureMemStrategy M) (ns : ℕ → ℕ), (∀ i, 0 < ns i) ∧
      ∀ t : ℕ, 1 ≤ t →
        {i : ℕ | ns i ≤ t ∧ δ ≤ bmStageExp m₁ σm σα (τs i).toP2 t}.encard ≤ (M + 1 : ℕ∞) :=
  BMW.lemma5_main m₁ σm σα δ hδ

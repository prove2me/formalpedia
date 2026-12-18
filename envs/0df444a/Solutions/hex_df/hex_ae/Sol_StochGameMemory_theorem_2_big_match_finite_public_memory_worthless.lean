-- Prove2me | solution 1 for StochGameMemory.theorem_2_big_match_finite_public_memory_worthless
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:42:43.22794+00:00
-- url     : https://prove2.me/submissions/aaee77b9-7daa-4464-87a1-e6daad1fab4c

import Mathlib
import Theorems.hex_e8.hex_84.Thm_StochGameMemory_lemma_5_big_match_counting
import Theorems.hex_a3.hex_0b.Thm_StochGameMemory_pure_mixture_gamma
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
variable {M : ℕ} (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
  (σα : MemStrategy BMState BMAct (Fin M))
theorem r_bounds (z : BMState) (a : BMAct) (b : Fin 2) :
    0 ≤ bigMatch.r z a b ∧ bigMatch.r z a b ≤ 1 := by
  cases z <;> cases a <;> fin_cases b <;> simp [bigMatch]
theorem integrable_stage (τ : P2Strategy BMState (Fin M) BMAct (Fin 2)) (t : ℕ) :
    Integrable (fun ω : Play BMState (Fin M) BMAct (Fin 2) => stagePayoff bigMatch ω t)
      (bmMeasure m₁ σm σα τ) :=
  integrable_coord _ (t - 1) (fun y => bigMatch.r y.z y.i y.j) 1 (fun y => by
    obtain ⟨h0, h1⟩ := r_bounds y.z y.i y.j
    rw [abs_le]; constructor <;> linarith)
theorem stage_bounds (τ : P2Strategy BMState (Fin M) BMAct (Fin 2)) (t : ℕ) :
    0 ≤ bmStageExp m₁ σm σα τ t ∧ bmStageExp m₁ σm σα τ t ≤ 1 := by
  constructor
  · exact integral_nonneg fun ω => (r_bounds _ _ _).1
  · calc _ ≤ ∫ _ω, (1 : ℝ) ∂(bmMeasure m₁ σm σα τ) :=
          integral_mono (integrable_stage m₁ σm σα τ t) (integrable_const _)
            fun ω => (r_bounds _ _ _).2
      _ = 1 := by simp
theorem gamma_eq (τ : P2Strategy BMState (Fin M) BMAct (Fin 2)) (n : ℕ) :
    bmGamma m₁ σm σα τ n = (1 / (n : ℝ)) * ∑ t ∈ Icc 1 n, bmStageExp m₁ σm σα τ t := by
  unfold bmGamma gammaN avgPayoff bmStageExp
  rw [integral_const_mul, integral_finsetSum _ (fun t _ => integrable_stage m₁ σm σα τ t)]
theorem cesaro_limsup (a : ℕ → ℝ) (c δ : ℝ) (T : ℕ) (hc0 : 0 ≤ c) (hcδ : c < δ)
    (ha1 : ∀ t, a t ≤ 1) (haT : ∀ t, T ≤ t → a t ≤ c) :
    limsup (fun n : ℕ => (((1 / (n : ℝ)) * ∑ t ∈ Icc 1 n, a t : ℝ) : EReal)) atTop ≤
      (δ : EReal) := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((T : ℝ) / (δ - c))
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  apply EReal.coe_le_coe_iff.mpr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsum : ∑ t ∈ Icc 1 n, a t ≤ ∑ t ∈ Icc 1 n, (c + (if t < T then (1 : ℝ) else 0)) :=
    sum_le_sum fun t _ => by
      split_ifs with h
      · linarith [ha1 t]
      · linarith [haT t (by omega)]
  have hcount : ∑ t ∈ Icc 1 n, (if t < T then (1 : ℝ) else 0) ≤ T := by
    rw [Finset.sum_boole]
    have : ((Icc 1 n).filter (fun t => t < T)).card ≤ T := by
      calc _ ≤ (range T).card := card_le_card (fun t ht => by simp at ht ⊢; omega)
        _ = T := card_range T
    exact_mod_cast this
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hsum
  have hN' : (T : ℝ) < (δ - c) * n := by
    have h1 := (div_lt_iff₀ (by linarith : (0 : ℝ) < δ - c)).mp hN
    have h2 : (N : ℝ) ≤ n := by exact_mod_cast (by omega : N ≤ n)
    nlinarith
  have h3 : (1 / (n : ℝ)) * ∑ t ∈ Icc 1 n, a t ≤ (1 / (n : ℝ)) * (n * c + T) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : ((n + 1 - 1 : ℕ) : ℝ) = n := by simp
    rw [this] at hsum; linarith
  calc _ ≤ (1 / (n : ℝ)) * (n * c + T) := h3
    _ = c + T / n := by field_simp
    _ ≤ δ := by
        have : (T : ℝ) / n ≤ δ - c := by rw [div_le_iff₀ hnpos]; linarith
        linarith
theorem theorem2_main (δ : ℝ) (hδ : 0 < δ) :
    (∃ τ : P2Strategy BMState (Fin M) BMAct (Fin 2),
      limsup (fun n : ℕ => ((bmGamma m₁ σm σα τ n : ℝ) : EReal)) atTop ≤ (δ : EReal)) ∧
    (∃ (k : ℕ) (_ : 0 < k) (τs : Fin k → PureMemStrategy M),
      limsup (fun n : ℕ =>
          (((1 / (k : ℝ)) * ∑ i, bmGamma m₁ σm σα (τs i).toP2 n : ℝ) : EReal)) atTop ≤
        (δ : EReal)) := by
  obtain ⟨τs, ns, -, hcount⟩ :=
    lemma_5_big_match_counting M m₁ σm (δ / 2) (by positivity) σα
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * ((M : ℝ) + 1) / δ)
  have hKr : (0 : ℝ) < K := lt_trans (by positivity) hK
  have hKpos : 0 < K := by exact_mod_cast hKr
  have hK2 : 2 * ((M : ℝ) + 1) < K * δ := (div_lt_iff₀ hδ).mp hK
  let τK : Fin K → PureMemStrategy M := fun i => τs i
  let T : ℕ := (univ : Finset (Fin K)).sup (fun i => ns i)
  let a : ℕ → ℝ := fun t => (1 / (K : ℝ)) * ∑ i : Fin K, bmStageExp m₁ σm σα (τK i).toP2 t
  have ha1 : ∀ t, a t ≤ 1 := by
    intro t
    have : ∑ i : Fin K, bmStageExp m₁ σm σα (τK i).toP2 t ≤ ∑ _i : Fin K, (1 : ℝ) :=
      sum_le_sum fun i _ => (stage_bounds m₁ σm σα _ t).2
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    calc a t ≤ (1 / (K : ℝ)) * K := mul_le_mul_of_nonneg_left this (by positivity)
      _ = 1 := by field_simp
  have haT : ∀ t, max T 1 ≤ t → a t ≤ (M + 1) / K + δ / 2 := by
    intro t ht
    set bad := (univ : Finset (Fin K)).filter
      (fun i => δ / 2 ≤ bmStageExp m₁ σm σα (τK i).toP2 t) with hbad
    have hsub : ((bad.map Fin.valEmbedding : Finset ℕ) : Set ℕ) ⊆
        {i : ℕ | ns i ≤ t ∧ δ / 2 ≤ bmStageExp m₁ σm σα (τs i).toP2 t} := by
      intro x hx
      simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, hbad, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      refine ⟨?_, hi⟩
      have h1 : ns i ≤ T := Finset.le_sup (f := fun i : Fin K => ns i) (Finset.mem_univ i)
      simp only [Fin.valEmbedding_apply]
      omega
    have hc : (bad.card : ℕ∞) ≤ (M + 1 : ℕ∞) := by
      calc (bad.card : ℕ∞) = ((bad.map Fin.valEmbedding : Finset ℕ) : Set ℕ).encard := by
            rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map]
        _ ≤ _ := Set.encard_le_encard hsub
        _ ≤ _ := hcount t (by omega)
    have hc' : (bad.card : ℝ) ≤ M + 1 := by
      have : bad.card ≤ M + 1 := by exact_mod_cast hc
      exact_mod_cast this
    have hs : ∑ i : Fin K, bmStageExp m₁ σm σα (τK i).toP2 t ≤
        ∑ i : Fin K, ((if δ / 2 ≤ bmStageExp m₁ σm σα (τK i).toP2 t then (1 : ℝ) else 0) + δ / 2) :=
      sum_le_sum fun i _ => by
        have := (stage_bounds m₁ σm σα (τK i).toP2 t)
        split_ifs with h
        · linarith
        · push Not at h; linarith
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    rw [← hbad] at hs
    calc a t ≤ (1 / (K : ℝ)) * (bad.card + K * (δ / 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = bad.card / K + δ / 2 := by field_simp
      _ ≤ (M + 1) / K + δ / 2 := by gcongr
  have hmain : limsup (fun n : ℕ =>
      (((1 / (K : ℝ)) * ∑ i, bmGamma m₁ σm σα (τK i).toP2 n : ℝ) : EReal)) atTop ≤ (δ : EReal) := by
    have heq : ∀ n : ℕ, (1 / (K : ℝ)) * ∑ i, bmGamma m₁ σm σα (τK i).toP2 n =
        (1 / (n : ℝ)) * ∑ t ∈ Icc 1 n, a t := by
      intro n
      simp only [gamma_eq, a, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    simp_rw [heq]
    refine cesaro_limsup a ((M + 1) / K + δ / 2) δ (max T 1) (by positivity) ?_ ha1 haT
    have : ((M : ℝ) + 1) / K < δ / 2 := by rw [div_lt_iff₀ hKr]; linarith
    linarith
  obtain ⟨τ, hτ⟩ := pure_mixture_gamma bigMatch m₁ σm σα BMState.live K hKpos (fun i => τK i)
  refine ⟨⟨τ, ?_⟩, ⟨K, hKpos, τK, hmain⟩⟩
  have hfun : (fun n : ℕ => ((bmGamma m₁ σm σα τ n : ℝ) : EReal)) =
      fun n : ℕ => (((1 / (K : ℝ)) * ∑ i, bmGamma m₁ σm σα (τK i).toP2 n : ℝ) : EReal) :=
    funext fun n => congrArg (fun x : ℝ => (x : EReal)) (hτ n)
  rw [hfun]; exact hmain
end BMW
end StochGameMemory


open MeasureTheory ProbabilityTheory Filter
open StochGameMemory
theorem solution
    (M : ℕ) (m₁ : Fin M) (σm : MemoryProcess BMState BMAct (Fin 2) (Fin M))
    (δ : ℝ) (hδ : 0 < δ) (σα : MemStrategy BMState BMAct (Fin M)) :
    (∃ τ : P2Strategy BMState (Fin M) BMAct (Fin 2),
      limsup (fun n : ℕ => ((bmGamma m₁ σm σα τ n : ℝ) : EReal)) atTop ≤ (δ : EReal)) ∧
    (∃ (k : ℕ) (_ : 0 < k) (τs : Fin k → PureMemStrategy M),
      limsup (fun n : ℕ =>
          (((1 / (k : ℝ)) * ∑ i, bmGamma m₁ σm σα (τs i).toP2 n : ℝ) : EReal)) atTop ≤
        (δ : EReal)) :=
  BMW.theorem2_main m₁ σm σα δ hδ

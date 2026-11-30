-- Prove2me | solution 1 for QMatVecLB.CO2.alg_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:52:00.87013+00:00
-- url     : https://prove2.me/submissions/d61380d2-4321-41f0-8023-9243d47c711c

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core
open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt QMatVecLB.CO2
open scoped BigOperators Matrix
set_option autoImplicit false
namespace QMatVecLB.CO2.PATH
instance opensMeas (n : ℕ) : OpensMeasurableSpace (RMat n) :=
  (inferInstance : OpensMeasurableSpace (Fin n → Fin n → ℝ))
theorem norm_phaseExp (x : ℝ) : ‖phaseExp x‖ = 1 := by
  unfold phaseExp
  exact Complex.norm_exp_ofReal_mul_I _
theorem norm_funPhase {n k : ℕ} (K : Set (RVec n)) (f : RVec n → ℝ) (q : FunQuery n k) :
    ‖funPhase K f q‖ = 1 := by
  unfold funPhase
  split_ifs
  · exact norm_phaseExp _
  · simp
theorem norm_applyPhase {Q W : Type} [Fintype Q] [Fintype W] (φ : Q → ℂ)
    (hφ : ∀ q, ‖φ q‖ = 1) (ψ : Ket (Q × W)) : ‖applyPhase φ ψ‖ = ‖ψ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  show ‖φ z.1 * ψ z‖ ^ 2 = ‖ψ z‖ ^ 2
  rw [norm_mul, hφ, one_mul]
theorem norm_evolve {Q W : Type} [Fintype Q] [Fintype W] {t : ℕ} (C : QueryCircuit Q W t)
    (φ : Q → ℂ) (hφ : ∀ q, ‖φ q‖ = 1) (ψ : Ket (Q × W)) : ‖C.evolve φ ψ‖ = ‖ψ‖ := by
  unfold QueryCircuit.evolve
  have key : ∀ (l : List (Fin t)) (v : Ket (Q × W)),
      ‖l.foldl (fun v j => C.gates ⟨j.val + 1, by omega⟩ (applyPhase φ v)) v‖ = ‖v‖ := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons a l ih =>
      intro v
      rw [List.foldl_cons, ih, LinearIsometryEquiv.norm_map, norm_applyPhase φ hφ]
  rw [key, LinearIsometryEquiv.norm_map]
theorem sum_sq_eq {ι : Type} [Fintype ι] (v : EuclideanSpace ℂ ι) : ∑ z, ‖v z‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
theorem continuous_phaseExp : Continuous phaseExp := by
  unfold phaseExp; fun_prop
theorem continuous_hardF {n : ℕ} [NeZero n] (α β : ℝ) (x : RVec n) :
    Continuous (fun A : RMat n => hardF α β A x) := by
  unfold hardF
  have h : ∀ i j : Fin n, Continuous (fun A : RMat n => A i j) := fun i j =>
    (continuous_apply j).comp (continuous_apply i)
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun j _ =>
    (continuous_finsetSum _ fun i _ => (h i j).mul continuous_const).pow 2)) continuous_const
theorem continuous_funPhase {n k : ℕ} [NeZero n] (q : FunQuery n k) :
    Continuous (fun A : RMat n => funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A) q) := by
  unfold funPhase
  split_ifs
  · exact continuous_phaseExp.comp (continuous_const.mul (continuous_hardF _ _ _))
  · exact continuous_const
theorem continuous_evolve {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ}
    (C : QueryCircuit (FunQuery n k) W t) (ψ : Ket (FunQuery n k × W)) :
    Continuous (fun A : RMat n =>
      C.evolve (funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A)) ψ) := by
  unfold QueryCircuit.evolve
  have hap : ∀ v : RMat n → Ket (FunQuery n k × W), Continuous v →
      Continuous (fun A => applyPhase (funPhase (unitBall n)
        (hardF (hardAlpha n) (hardBeta n) A)) (v A)) := by
    intro v hv
    unfold applyPhase
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun z => ?_)
    exact (continuous_funPhase z.1).mul ((PiLp.continuous_apply 2 _ z).comp hv)
  have key : ∀ (l : List (Fin t)) (v : RMat n → Ket (FunQuery n k × W)), Continuous v →
      Continuous (fun A => l.foldl (fun v j => C.gates ⟨j.val + 1, by omega⟩
        (applyPhase (funPhase (unitBall n) (hardF (hardAlpha n) (hardBeta n) A)) v)) (v A)) := by
    intro l
    induction l with
    | nil => intro v hv; exact hv
    | cons a l ih =>
      intro v hv
      simp only [List.foldl_cons]
      exact ih _ ((C.gates _).continuous.comp (hap v hv))
  exact key _ _ continuous_const
end QMatVecLB.CO2.PATH
open QMatVecLB.CO2.PATH in
theorem solution {n k : ℕ} [NeZero n] {W : Type} [Fintype W] {t : ℕ} {Y : Type}
    (alg : QueryAlg (FunQuery n k) W Y t) :
    (∀ A : RMat n, ∑ z, outProb alg A z = 1) ∧
    (∀ z, Measurable (fun A : RMat n => outProb alg A z)) := by
  refine ⟨fun A => ?_, fun z => ?_⟩
  · unfold outProb
    rw [sum_sq_eq, norm_evolve _ _ (norm_funPhase _ _) _, alg.normalized, one_pow]
  · unfold outProb
    refine Continuous.measurable ?_
    exact (((PiLp.continuous_apply 2 _ z).comp (continuous_evolve _ _)).norm).pow 2

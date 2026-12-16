-- Prove2me | solution 1 for Chemotaxis.HigherDim.Existence.exists_maximal_solution
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:30:53.784254+00:00
-- url     : https://prove2.me/submissions/63afddaf-0039-4084-841f-fafa95d6a659

import Definitions.hex_a9.hex_c1.Def_Chemotaxis_HigherDim_Existence_MaximalSolutionContinuation
import Definitions.hex_57.hex_08.Def_Chemotaxis_HigherDim_Existence_MildContinuation
import Definitions.hex_f8.hex_1f.Def_Chemotaxis_HigherDim_Existence_MildSolution
import Definitions.hex_fa.hex_1b.Def_Chemotaxis_HigherDim_Existence_Picard
import Definitions.hex_c4.hex_6d.Def_Chemotaxis_HigherDim_SmallSup
import Mathlib
import Theorems.hex_21.hex_25.Thm_Chemotaxis_HigherDim_Existence_evolution_classical_equation
import Theorems.hex_e1.hex_c2.Thm_Chemotaxis_HigherDim_Existence_heat_holder_second_estimate
import Theorems.hex_ab.hex_2b.Thm_Chemotaxis_HigherDim_Existence_mild_agree_short_prefix
import Theorems.hex_5a.hex_7c.Thm_Chemotaxis_HigherDim_Existence_mild_forcing_holder
import Theorems.hex_b2.hex_54.Thm_Chemotaxis_HigherDim_Existence_ms_signal_slab

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set Filter Topology Laplacian InnerProductSpace
open scoped ContDiff
namespace Chemotaxis.HigherDim
local notation "E" n:max => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {Ω : Set (E n)} {φ w : E n → ℝ}
/-- The closure is a neighbourhood of any interior point. -/
lemma closure_nhds (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : closure Ω ∈ 𝓝 x :=
  mem_of_superset (hΩ.isOpen.mem_nhds hx) subset_closure
/-- The closure gradient is continuously differentiable on the closure. -/
lemma gradC_contDiffOn (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) :
    ContDiffOn ℝ 1 (gradC Ω w) (closure Ω) := by
  have hd : ContDiffOn ℝ 1 (fderivWithin ℝ w (closure Ω)) (closure Ω) :=
    hw.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
  exact (InnerProductSpace.toDual ℝ (E n)).symm.contDiff.comp_contDiffOn hd
/-- The closure gradient equals the ordinary gradient in the interior. -/
lemma gradC_eq_gradient (hΩ : IsSmoothBoundedDomain Ω φ)
    {x : E n} (hx : x ∈ Ω) : gradC Ω w x = gradient w x := by
  rw [gradC, gradient, fderivWithin_of_mem_nhds (closure_nhds hΩ hx)]
/-- A coordinate of the Riesz representative is the functional on the corresponding basis vector. -/
lemma dual_coord (l : E n →L[ℝ] ℝ) (i : Fin n) :
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
      l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  calc
    ((InnerProductSpace.toDual ℝ (E n)).symm l) i =
        inner ℝ (EuclideanSpace.basisFun (Fin n) ℝ i)
          ((InnerProductSpace.toDual ℝ (E n)).symm l) :=
      (EuclideanSpace.basisFun_inner _ _ _ _).symm
    _ = l (EuclideanSpace.basisFun (Fin n) ℝ i) := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
/-- Each diagonal derivative of the closure gradient is the corresponding second derivative. -/
lemma gradC_derivative_coord
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) (i : Fin n) :
    (fderiv ℝ (gradC Ω w) x (EuclideanSpace.basisFun (Fin n) ℝ i)) i =
      fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i)
        (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let T : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
    (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hd1 : ContDiffAt ℝ 1 (fderiv ℝ w) x :=
    (hw.contDiffAt (closure_nhds hΩ hx)).fderiv_right (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    (hd1.differentiableAt (by norm_num)).hasFDerivAt
  have hT : HasFDerivAt (T ∘ fderiv ℝ w)
      (T.comp (fderiv ℝ (fderiv ℝ w) x)) x :=
    T.hasFDerivAt.comp x hd
  have he : gradC Ω w =ᶠ[𝓝 x] T ∘ fderiv ℝ w := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    change (InnerProductSpace.toDual ℝ (E n)).symm
        (fderivWithin ℝ w (closure Ω) y) =
      (InnerProductSpace.toDual ℝ (E n)).symm (fderiv ℝ w y)
    rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hy)]
  rw [he.fderiv_eq, hT.fderiv]
  change ((InnerProductSpace.toDual ℝ (E n)).symm
    (fderiv ℝ (fderiv ℝ w) x (EuclideanSpace.basisFun (Fin n) ℝ i))) i = _
  exact dual_coord _ _
/-- The closure trace equals the Mathlib Laplacian at interior points. -/
lemma lapC_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : E n} (hx : x ∈ Ω) :
    lapC Ω w x = Δ w x := by
  rw [lapC, laplacian_eq_iteratedFDeriv_orthonormalBasis w
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
    gradC_derivative_coord hΩ hw hx i]
  simp [iteratedFDeriv_two_apply]
end Chemotaxis.HigherDim
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped ContDiff
namespace Chemotaxis.HigherDim
/-- The divergence is unchanged by equality on a neighbourhood inside the domain. -/
lemma divergence_eq_of_eqOn {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hFG : EqOn F G Ω) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    divergence F x = divergence G x := by
  have he : F =ᶠ[𝓝 x] G := by
    filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
    exact hFG hy
  unfold divergence
  rw [he.fderiv_eq]
/-- The divergence product rule with an explicitly supplied scalar derivative. -/
lemma divergence_smul_of_hasFDerivAt {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {a' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (ha : HasFDerivAt a a' x)
    (hF : DifferentiableAt ℝ F x) :
    divergence (fun y => a y • F y) x = a x * divergence F x + a' (F x) := by
  have hd : fderiv ℝ (fun y => a y • F y) x =
      a x • fderiv ℝ F x + a'.smulRight (F x) :=
    (ha.smul hF.hasFDerivAt).fderiv
  have hs : (∑ i : Fin n, a' (EuclideanSpace.single i (1 : ℝ)) * F x i) =
      a' (F x) := by
    calc
      _ = inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm a')
          (F x) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.inner_apply, dual_coord, EuclideanSpace.basisFun_apply]
      _ = _ := InnerProductSpace.toDual_symm_apply
  have hi : ∀ i : Fin n,
      (fderiv ℝ (fun y => a y • F y) x (EuclideanSpace.single i (1 : ℝ))) i =
        a x * (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) i +
          a' (EuclideanSpace.single i (1 : ℝ)) * F x i := by
    intro i
    simp [hd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  unfold divergence
  simp only [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
/-- The ordinary gradient is differentiable at interior points. -/
lemma gradient_differentiableAt_on {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : DifferentiableAt ℝ (gradient w) x := by
  have hg := ((gradC_contDiffOn hΩ hw).contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)
  apply hg.congr_of_eventuallyEq
  filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
  exact (gradC_eq_gradient hΩ hy).symm
/-- The divergence of the ordinary gradient equals the Laplacian in the interior. -/
lemma divergence_gradient_eq_laplacian {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    (hw : ContDiffOn ℝ 2 w (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) : divergence (gradient w) x = Δ w x := by
  calc
    _ = divergence (gradC Ω w) x :=
      divergence_eq_of_eqOn hΩ (fun y hy => (gradC_eq_gradient hΩ hy).symm) hx
    _ = lapC Ω w x := by
      simp only [divergence, lapC, fderivWithin_of_mem_nhds (closure_nhds hΩ hx),
        EuclideanSpace.basisFun_apply]
    _ = _ := lapC_eq hΩ hw hx
/-- The signal field is differentiable wherever its scalar base is nonzero. -/
lemma signalField_differentiableAt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    DifferentiableAt ℝ (signalField P v) x := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  exact (ha.smul (gradient_differentiableAt_on hΩ hv hx).hasFDerivAt).differentiableAt
/-- The signal-field product rule before substituting the elliptic equation. -/
lemma signalField_divergence_eq {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {φ v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hΩ : IsSmoothBoundedDomain Ω φ) {P : Parameters}
    (hv : ContDiffOn ℝ 2 v (closure Ω)) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Ω) (hbase : 1 + v x ≠ 0) :
    divergence (signalField P v) x =
      (1 + v x) ^ (-P.β) * Δ v x -
        P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2 := by
  have hdv := ((hv.contDiffAt (closure_nhds hΩ hx)).differentiableAt
    (by norm_num)).hasFDerivAt
  have ha : HasFDerivAt (fun y => (1 + v y) ^ (-P.β))
      ((-P.β * (1 + v x) ^ (-P.β - 1)) • fderiv ℝ v x) x :=
    (hdv.const_add 1).rpow_const (Or.inl hbase)
  change divergence (fun y => (1 + v y) ^ (-P.β) • gradient v y) x = _
  rw [divergence_smul_of_hasFDerivAt ha (gradient_differentiableAt_on hΩ hv hx),
    divergence_gradient_eq_laplacian hΩ hv hx]
  change (1 + v x) ^ (-P.β) * Δ v x +
    (-P.β * (1 + v x) ^ (-P.β - 1)) * fderiv ℝ v x (gradient v x) = _
  rw [← inner_gradient_eq_fderiv, real_inner_self_eq_norm_sq]
  ring
end Chemotaxis.HigherDim
end

section
open Set Filter Topology InnerProductSpace
open scoped ContDiff BigOperators
open scoped Manifold
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ}
/-- First-jet convergence implies uniform convergence. -/
theorem c1_convergence_implies_uniform {Ω : Set (_root_.Chemotaxis.HigherDim.Existence.E n)} {φ : Scalar n}
    (hΩ : IsSmoothBoundedDomain Ω φ)
    {f : ℕ → KFun Ω} {g : KFun Ω}
    (hf : ∀ j, C1Regular Ω (ambient Ω (f j)))
    (hg : C1Regular Ω (ambient Ω g))
    (hlim : ConvergesFor
      (fun u v => c1Norm Ω (ambient Ω (u - v))) f g) :
    Tendsto f atTop (𝓝 g) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := hlim ε hε
  refine ⟨N, ?_⟩
  intro j hj
  have hr := je_c1_reg hΩ (g := ambient Ω (f j - g)) (by
    rw [je_ambient_sub]
    exact (hf j).1.sub hg.1 : ContDiffOn ℝ 1 (ambient Ω (f j - g)) (closure Ω))
  rw [dist_eq_norm, ← (supNorm_ambient Ω (f j - g)).2]
  exact (je_c1_components hr).1.trans_lt (hN j hj)
end
end Chemotaxis.HigherDim.Existence
end

section
open MeasureTheory Set Filter Topology Laplacian
open scoped BigOperators
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
attribute [local instance 2000] ho_jets_normedGroup ho_jets_seminormedGroup ho_jets_normedSpace
  ho_jets_t2 ho_graph_addGroup ho_graph_module ho_graph_normedGroup ho_graph_seminormedGroup
  ho_graph_normedSpace ho_graph_continuousAdd ho_graph_continuousSMul ho_graph_normSMul
  ho_graph_continuousENorm
/-- Existence follows from the approximate kernel and the explicit correction. -/
theorem exists_neumannHeat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) :
    Nonempty (NeumannHeat Ω φ) := by
  obtain ⟨D⟩ := exists_parametrix_data hn hΩ
  exact ⟨heatFromParametrix hn hΩ D⟩
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- H03: after one unit of time, the required smoothing norms are uniformly bounded. -/
theorem heat_large_time_estimates
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, 1 ≤ t → ∀ f,
      HolderFinite Ω θ (dWithin Ω (ambient Ω (H.op t f))) ∧
      c2Norm Ω (ambient Ω (H.op t f)) + ‖H.dt t f‖ +
        c1HolderNorm Ω θ (ambient Ω (H.op t f)) ≤ C * ‖f‖ := by
  obtain ⟨B, hB, hbasic⟩ := heat_basic_estimates hn hΩ H
  obtain ⟨A, hA, hholder⟩ := heat_first_holder_estimate hn hΩ H hθ0 hθ1
  refine ⟨B + A, add_pos hB hA, ?_⟩
  intro t ht f
  let g := H.op (t - 1) f
  have hg : ‖g‖ ≤ ‖f‖ := H.spec.contractive (t - 1) (sub_nonneg.mpr ht) f
  have htone : (1 : ℝ) ∈ Ioc 0 1 := ⟨zero_lt_one, le_rfl⟩
  have he : H.op t f = H.op 1 g := by
    have hh : (1 : ℝ) + (t - 1) = t := by ring
    calc
      H.op t f = H.op (1 + (t - 1)) f := by rw [hh]
      _ = H.op 1 g := by
        rw [H.spec.add 1 (t - 1) zero_le_one (sub_nonneg.mpr ht),
          ContinuousLinearMap.comp_apply]
  have hdt := he_dt_of_op_eq H (zero_lt_one.trans_le ht) zero_lt_one he
  obtain ⟨hfinite, hhold⟩ := hholder 1 htone g
  have hsec := (hbasic 1 htone g).2
  rw [Real.one_rpow, mul_one] at hhold hsec
  rw [he, hdt]
  refine ⟨hfinite, ?_⟩
  calc
    _ ≤ B * ‖g‖ + A * ‖g‖ := add_le_add hsec hhold
    _ = (B + A) * ‖g‖ := by ring
    _ ≤ (B + A) * ‖f‖ := mul_le_mul_of_nonneg_left hg (add_nonneg hB.le hA.le)
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : E n → ℝ}
/-- The inserted zero guarantees nonnegativity even before a finite bound
for the concrete supremum has been established. -/
 lemma dh_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] (f : E n → Y) :
    0 ≤ supNorm Ω f := by
  unfold supNorm normValues
  exact Real.sSup_nonneg' ⟨0, Set.mem_insert 0 _, le_rfl⟩
/-- The zero ambient representative commutes with subtraction. -/
 lemma dh_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp only [Pi.sub_apply, ambient_apply _ hx]
    rfl
  · simp [ambient, hx]
/-- Subtraction preserves classical data and subtracts both derivative traces. -/
 lemma dh_sub_jets (hΩ : IsSmoothBoundedDomain Ω φ) {f g : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hg : C2Regular Ω (ambient Ω g)) :
    C2Regular Ω (ambient Ω (f - g)) ∧
      EqOn (dWithin Ω (ambient Ω (f - g)))
        (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) ∧
      EqOn (d2Within Ω (ambient Ω (f - g)))
        (d2Within Ω (ambient Ω f) - d2Within Ω (ambient Ω g)) (closure Ω) := by
  have hu := uniqueDiffOn_closure hΩ
  have hc : ContDiffOn ℝ 2 (ambient Ω (f - g)) (closure Ω) := by
    rw [dh_ambient_sub]
    exact hf.1.sub hg.1
  have hd : EqOn (dWithin Ω (ambient Ω (f - g)))
      (dWithin Ω (ambient Ω f) - dWithin Ω (ambient Ω g)) (closure Ω) := by
    intro x hx
    change fderivWithin ℝ (ambient Ω (f - g)) (closure Ω) x = _
    rw [dh_ambient_sub]
    exact fderivWithin_sub (hu x hx)
      (hf.1.differentiableOn (by norm_num) x hx)
      (hg.1.differentiableOn (by norm_num) x hx)
  refine ⟨c2Regular_of_contDiffOn hΩ hc, hd, ?_⟩
  intro x hx
  have hf' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
    hf.1.fderivWithin hu (by norm_num)
  have hg' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω g)) (closure Ω) :=
    hg.1.fderivWithin hu (by norm_num)
  change fderivWithin ℝ (dWithin Ω (ambient Ω (f - g))) (closure Ω) x = _
  rw [fderivWithin_congr' hd hx]
  exact fderivWithin_sub (hu x hx)
    (hf'.differentiableOn (by norm_num) x hx)
    (hg'.differentiableOn (by norm_num) x hx)
/-- Each pointwise jet is bounded by the full second-jet norm. -/
 lemma dh_point_jets {f : Scalar n} (hf : C2Regular Ω f)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖f x‖ ≤ c2Norm Ω f ∧
      ‖dWithin Ω f x‖ ≤ c2Norm Ω f ∧
      ‖d2Within Ω f x‖ ≤ c2Norm Ω f := by
  have h0 := dh_sup_nonneg (Ω := Ω) f
  have h1 := dh_sup_nonneg (Ω := Ω) (dWithin Ω f)
  have h2 := dh_sup_nonneg (Ω := Ω) (d2Within Ω f)
  unfold c2Norm c1Norm
  exact ⟨by linarith only [dh_norm_le_sup hf.2.1 hx, h1, h2],
    by linarith only [dh_norm_le_sup hf.2.2.1 hx, h0, h2],
    by linarith only [dh_norm_le_sup hf.2.2.2 hx, h0, h1]⟩
/-- A pairwise increment estimate transfers finiteness and bounds the seminorm. -/
 lemma dh_holder_pairwise_bound {θ : ℝ} {f g v : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g))
    (h : ∀ x y : E n, ‖ambient Ω v x - ambient Ω v y‖ ≤
      ‖ambient Ω f x - ambient Ω f y‖ + ‖ambient Ω g x - ambient Ω g y‖) :
    HolderFinite Ω θ (ambient Ω v) ∧
      holderSeminorm Ω θ (ambient Ω v) ≤
        holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
  have hf0 : 0 ≤ holderSeminorm Ω θ (ambient Ω f) :=
    le_csSup hf (Set.mem_insert 0 _)
  have hg0 : 0 ≤ holderSeminorm Ω θ (ambient Ω g) :=
    le_csSup hg (Set.mem_insert 0 _)
  have hb : ∀ r ∈ holderValues Ω θ (ambient Ω v),
      r ≤ holderSeminorm Ω θ (ambient Ω f) + holderSeminorm Ω θ (ambient Ω g) := by
    intro r hr
    change r ∈ insert 0 {z | ∃ x ∈ closure Ω, ∃ y ∈ closure Ω,
      x ≠ y ∧ z = ‖ambient Ω v x - ambient Ω v y‖ / ‖x - y‖ ^ θ} at hr
    rcases Set.mem_insert_iff.mp hr with he | he
    · rw [he]
      exact add_nonneg hf0 hg0
    · obtain ⟨x, hx, y, hy, hxy, rfl⟩ := he
      have hfp : ‖ambient Ω f x - ambient Ω f y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω f) :=
        le_csSup hf (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      have hgp : ‖ambient Ω g x - ambient Ω g y‖ / ‖x - y‖ ^ θ ≤
          holderSeminorm Ω θ (ambient Ω g) :=
        le_csSup hg (Set.mem_insert_of_mem 0 ⟨x, hx, y, hy, hxy, rfl⟩)
      calc
        _ ≤ (‖ambient Ω f x - ambient Ω f y‖ +
            ‖ambient Ω g x - ambient Ω g y‖) / ‖x - y‖ ^ θ :=
          div_le_div_of_nonneg_right (h x y) (Real.rpow_nonneg (norm_nonneg _) _)
        _ = _ + _ := add_div _ _ _
        _ ≤ _ := add_le_add hfp hgp
  exact ⟨⟨_, hb⟩, csSup_le ⟨0, Set.mem_insert 0 _⟩ hb⟩
/-- The difference norm controls the change of the Hölder norm. -/
 lemma dh_holder_triangle {θ : ℝ} {f g : KFun Ω}
    (hf : HolderFinite Ω θ (ambient Ω f))
    (hg : HolderFinite Ω θ (ambient Ω g)) :
    holderNorm Ω θ (ambient Ω f) ≤
      holderNorm Ω θ (ambient Ω (f - g)) + holderNorm Ω θ (ambient Ω g) := by
  have hd : HolderFinite Ω θ (ambient Ω (f - g)) := by
    apply (dh_holder_pairwise_bound (v := f - g) hf hg ?_).1
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : (ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y) =
        (ambient Ω f x - ambient Ω f y) - (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_sub_le _ _
  have hs := (dh_holder_pairwise_bound (v := f) hd hg (by
    intro x y
    rw [dh_ambient_sub]
    simp only [Pi.sub_apply]
    have he : ambient Ω f x - ambient Ω f y =
        ((ambient Ω f x - ambient Ω g x) - (ambient Ω f y - ambient Ω g y)) +
        (ambient Ω g x - ambient Ω g y) := by ring
    rw [he]
    exact norm_add_le _ _)).2
  have hv : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by
    calc
      ‖f‖ = ‖(f - g) + g‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
  unfold holderNorm
  rw [(supNorm_ambient Ω f).2, (supNorm_ambient Ω (f - g)).2, (supNorm_ambient Ω g).2]
  linarith only [hs, hv]
/-- The second-jet graph retains the Neumann condition in its first component. -/
 def dh_secondGraph (Ω : Set (E n)) (φ : E n → ℝ) : Set (dh_SecondPair Ω) :=
  {p | p.1 ∈ dh_firstGraph Ω φ ∧ C2Regular Ω (ambient Ω p.1.1) ∧
    ∀ x : ↥(closure Ω), p.2 x = d2Within Ω (ambient Ω p.1.1) x}
/-- Package the two derivative traces of a classical function. -/
 def dh_secondPair (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C2Regular Ω (ambient Ω f)) : dh_SecondPair Ω := by
  refine (dh_firstPair hΩ f (c2_controls_c1 hΩ hf).1,
    { toFun := fun x => d2Within Ω (ambient Ω f) x
      continuous_toFun := ?_
      map_bounded' := ?_ })
  · have h1 : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω f)) (closure Ω) :=
      hf.1.fderivWithin (uniqueDiffOn_closure hΩ) (by norm_num)
    exact continuousOn_iff_continuous_domRestrict.mp
      (h1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl)
  · refine ⟨2 * supNorm Ω (d2Within Ω (ambient Ω f)), ?_⟩
    intro x y
    calc
      dist _ _ ≤ ‖d2Within Ω (ambient Ω f) x‖ +
          ‖d2Within Ω (ambient Ω f) y‖ := dist_le_norm_add_norm _ _
      _ ≤ _ := by
        linarith only [dh_norm_le_sup hf.2.2.2 x.property,
          dh_norm_le_sup hf.2.2.2 y.property]
/-- The canonical second-jet pair lies in the graph. -/
 lemma dh_secondPair_mem (hΩ : IsSmoothBoundedDomain Ω φ) {f : KFun Ω}
    (hf : C2Regular Ω (ambient Ω f)) (hb : NeumannBC Ω φ (ambient Ω f)) :
    dh_secondPair hΩ f hf ∈ dh_secondGraph Ω φ :=
  ⟨dh_firstPair_mem hΩ (c2_controls_c1 hΩ hf).1 hb, hf, fun _ => rfl⟩
/-- The second-jet graph is stable under addition. -/
 lemma dh_secondGraph_add (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) : p + q ∈ dh_secondGraph Ω φ := by
  have hfirst : (p + q).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_add hΩ hp.1 hq.1
  have he : ambient Ω ((p + q).1.1) = ambient Ω p.1.1 + ambient Ω q.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((p + q).1.1)) (closure Ω) := by
    rw [he]
    exact hp.2.1.1.add hq.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((p + q).1.1)))
      (dWithin Ω (ambient Ω p.1.1) + dWithin Ω (ambient Ω q.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change p.1.2 y + q.1.2 y = dWithin Ω (ambient Ω ((p + q).1.1)) x at h
    rw [hp.1.2.2 y, hq.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  have hq' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω q.1.1)) (closure Ω) :=
    hq.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change p.2 x + q.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((p + q).1.1))) (closure Ω) x
  rw [hp.2.2 x, hq.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_add (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property)
    (hq'.differentiableOn (by norm_num) x x.property)).symm
/-- The second-jet graph is stable under scalar multiplication. -/
 lemma dh_secondGraph_smul (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : ℝ) {p : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ) :
    c • p ∈ dh_secondGraph Ω φ := by
  have hfirst : (c • p).1 ∈ dh_firstGraph Ω φ := dh_firstGraph_smul hΩ c hp.1
  have he : ambient Ω ((c • p).1.1) = c • ambient Ω p.1.1 := by
    classical
    funext x
    by_cases hx : x ∈ closure Ω <;> simp [ambient, hx]
  have hc : ContDiffOn ℝ 2 (ambient Ω ((c • p).1.1)) (closure Ω) := by
    rw [he]
    exact contDiffOn_const.smul hp.2.1.1
  have hd : EqOn (dWithin Ω (ambient Ω ((c • p).1.1)))
      (c • dWithin Ω (ambient Ω p.1.1)) (closure Ω) := by
    intro x hx
    let y : ↥(closure Ω) := ⟨x, hx⟩
    have h := hfirst.2.2 y
    change c • p.1.2 y = dWithin Ω (ambient Ω ((c • p).1.1)) x at h
    rw [hp.1.2.2 y] at h
    exact h.symm
  have hu := uniqueDiffOn_closure hΩ
  have hp' : ContDiffOn ℝ 1 (dWithin Ω (ambient Ω p.1.1)) (closure Ω) :=
    hp.2.1.1.fderivWithin hu (by norm_num)
  refine ⟨hfirst, c2Regular_of_contDiffOn hΩ hc, ?_⟩
  intro x
  change c • p.2 x = fderivWithin ℝ
    (dWithin Ω (ambient Ω ((c • p).1.1))) (closure Ω) x
  rw [hp.2.2 x, fderivWithin_congr' hd x.property]
  exact (fderivWithin_const_smul (hu x x.property)
    (hp'.differentiableOn (by norm_num) x x.property) c).symm
/-- Linearity implies convexity of the second-jet graph. -/
 lemma dh_secondGraph_convex (hΩ : IsSmoothBoundedDomain Ω φ) :
    Convex ℝ (dh_secondGraph Ω φ) := by
  intro p hp q hq c d _ _ _
  exact dh_secondGraph_add hΩ (dh_secondGraph_smul hΩ c hp) (dh_secondGraph_smul hΩ d hq)
/-- The product distance and the concrete C² distance control one another. -/
 lemma dh_secondGraph_dist (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) :
    c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) ≤ 3 * dist p q ∧
      dist p q ≤ c2Norm Ω (ambient Ω (p.1.1 - q.1.1)) := by
  obtain ⟨hreg, _, hd⟩ := dh_sub_jets hΩ hp.2.1 hq.2.1
  have hpoint (x : ↥(closure Ω)) :
      (p.2 - q.2) x = d2Within Ω (ambient Ω (p.1.1 - q.1.1)) x := by
    change p.2 x - q.2 x = _
    (rw [hp.2.2 x, hq.2.2 x, hd x.property]; rfl)
  have hsup : supNorm Ω (d2Within Ω (ambient Ω (p.1.1 - q.1.1))) = ‖p.2 - q.2‖ := by
    apply le_antisymm
    · apply dh_sup_le (norm_nonneg _)
      intro x hx
      rw [← hpoint (⟨x, hx⟩ : ↥(closure Ω))]
      exact BoundedContinuousFunction.norm_coe_le_norm _ _
    · apply (BoundedContinuousFunction.norm_le (dh_sup_nonneg _)).2
      intro x
      rw [hpoint x]
      exact dh_norm_le_sup hreg.2.2.2 x.property
  obtain ⟨h1, h2⟩ := dh_firstGraph_dist hΩ hp.1 hq.1
  rw [dist_eq_norm] at h1 h2
  rw [c2Norm, hsup, dist_eq_norm, Prod.norm_def]
  change c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖ ≤
      3 * max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ∧
    max ‖p.1 - q.1‖ ‖p.2 - q.2‖ ≤
      c1Norm Ω (ambient Ω (p.1.1 - q.1.1)) + ‖p.2 - q.2‖
  refine ⟨?_, max_le (h2.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (le_add_of_nonneg_left ((norm_nonneg _).trans h2))⟩
  linarith only [h1, le_max_left ‖p.1 - q.1‖ ‖p.2 - q.2‖,
    le_max_right ‖p.1 - q.1‖ ‖p.2 - q.2‖]
/-- Completeness of the C² norm and closure of the Neumann condition
make the second-jet graph closed in the product of Banach spaces. -/
 lemma dh_secondGraph_closed (hΩ : IsSmoothBoundedDomain Ω φ) :
    IsClosed (dh_secondGraph Ω φ) := by
  apply isClosed_of_closure_subset
  intro p hp
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hp
  let f : ℕ → KFun Ω := fun j => (u j).1.1
  have hf (j : ℕ) : C2Regular Ω (ambient Ω (f j)) := (hu j).2.1
  have hC : CauchyFor (fun v w => c2Norm Ω (ambient Ω (v - w))) f := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 6) (by positivity)
    refine ⟨N, ?_⟩
    intro i hi j hj
    have htri := dist_triangle (u i) p (u j)
    rw [dist_comm p (u j)] at htri
    have hb := (dh_secondGraph_dist hΩ (hu i) (hu j)).1
    change c2Norm Ω (ambient Ω (f i - f j)) ≤ 3 * dist (u i) (u j) at hb
    linarith only [hb, htri, hN i hi, hN j hj]
  obtain ⟨g, hg, hconv⟩ := c2_complete hΩ hf hC
  have hconv1 : ConvergesFor (fun v w => c1Norm Ω (ambient Ω (v - w))) f g := by
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (c2_controls_c1 hΩ (dh_sub_jets hΩ (hf j) hg).1).2.trans_lt (hN j hj)
  have hbc := neumann_closed_c1 hΩ (fun j => (c2_controls_c1 hΩ (hf j)).1)
    (c2_controls_c1 hΩ hg).1 (fun j => (hu j).1.2.1) hconv1
  let q := dh_secondPair hΩ g hg
  have hq : q ∈ dh_secondGraph Ω φ := dh_secondPair_mem hΩ hg hbc
  have hlim' : Tendsto u atTop (𝓝 q) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    exact (dh_secondGraph_dist hΩ (hu j) hq).2.trans_lt (hN j hj)
  have hpq : p = q := by
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim' (ε / 2) (by positivity)
    have hNp := hN (max N M) (le_max_left N M)
    have hMq := hM (max N M) (le_max_right N M)
    have htri := dist_triangle p (u (max N M)) q
    rw [dist_comm p (u (max N M))] at htri
    linarith only [htri, hNp, hMq]
  rw [hpq]
  exact hq
/-- The heat family lifted into the closed second-jet graph. -/
 def dh_secondHeat (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (r : ℝ) (f : KFun Ω) : dh_SecondPair Ω :=
  if hr : 0 < r then dh_secondPair hΩ (H.op r f) ((H.spec.classical f).1 r hr)
  else 0
/-- At a positive lag the heat lift belongs to the graph. -/
 lemma dh_secondHeat_mem (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    dh_secondHeat hΩ H r f ∈ dh_secondGraph Ω φ := by
  simp only [dh_secondHeat, dif_pos hr]
  exact dh_secondPair_mem hΩ _ (H.spec.neumann r hr f)
/-- The value coordinate of the heat lift is the heat output itself. -/
 lemma dh_secondHeat_fst (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    (dh_secondHeat hΩ H r f).1.1 = H.op r f := by
  simp only [dh_secondHeat, dif_pos hr]
  rfl
/-- The value coordinate uniquely determines an element of the second-jet graph. -/
 lemma dh_secondGraph_eq (hΩ : IsSmoothBoundedDomain Ω φ)
    {p q : dh_SecondPair Ω} (hp : p ∈ dh_secondGraph Ω φ)
    (hq : q ∈ dh_secondGraph Ω φ) (he : p.1.1 = q.1.1) : p = q := by
  apply Prod.ext (dh_firstGraph_eq hΩ hp.1 hq.1 he)
  apply BoundedContinuousFunction.ext
  intro x
  rw [hp.2.2 x, hq.2.2 x, he]
/-- A fixed positive heat lag acts continuously into the second-jet product. -/
 lemma dh_secondHeat_lip (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    Continuous (dh_secondHeat hΩ H r) := by
  obtain ⟨C, hC, hbasic⟩ := heat_basic_estimates hn hΩ H
  let L := C * r ^ (-1 : ℝ)
  have hL : 0 ≤ L := mul_nonneg hC.le (Real.rpow_nonneg hr.1.le _)
  have hLip : LipschitzWith ⟨L, hL⟩ (dh_secondHeat hΩ H r) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    have hb := (dh_secondGraph_dist hΩ
      (dh_secondHeat_mem hΩ H hr.1 f) (dh_secondHeat_mem hΩ H hr.1 g)).2
    rw [dh_secondHeat_fst hΩ H hr.1 f, dh_secondHeat_fst hΩ H hr.1 g, ← map_sub] at hb
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) := hb
      _ ≤ c2Norm Ω (ambient Ω (H.op r (f - g))) + ‖H.dt r (f - g)‖ :=
        le_add_of_nonneg_right (norm_nonneg _)
      _ ≤ C * r ^ (-1 : ℝ) * ‖f - g‖ := (hbasic r hr (f - g)).2
      _ = L * dist f g := by rw [dist_eq_norm]
  exact hLip.continuous
/-- The norm of the heat lift is bounded by the concrete C² norm. -/
 lemma dh_secondHeat_norm (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {r : ℝ} (hr : 0 < r) (f : KFun Ω) :
    ‖dh_secondHeat hΩ H r f‖ ≤ c2Norm Ω (ambient Ω (H.op r f)) := by
  let p := dh_secondHeat hΩ H r f
  have hp : p ∈ dh_secondGraph Ω φ := dh_secondHeat_mem hΩ H hr f
  let K := c2Norm Ω (ambient Ω p.1.1)
  have hK : 0 ≤ K := by
    dsimp only [K, c2Norm, c1Norm]
    exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
  have h0 : ‖p.1.1‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    simpa only [ambient_apply p.1.1 x.property] using
      (dh_point_jets hp.2.1 x.property).1
  have h1 : ‖p.1.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.1.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.1
  have h2 : ‖p.2‖ ≤ K := by
    apply (BoundedContinuousFunction.norm_le hK).2
    intro x
    rw [hp.2.2 x]
    exact (dh_point_jets hp.2.1 x.property).2.2
  have h01 : ‖p.1‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h0 h1
  have hb : ‖p‖ ≤ K := by
    rw [Prod.norm_def]
    exact max_le h01 h2
  have hv : p.1.1 = H.op r f := dh_secondHeat_fst hΩ H hr f
  change ‖p‖ ≤ c2Norm Ω (ambient Ω (H.op r f))
  rw [← hv]
  exact hb
open scoped BigOperators in

/-- Hölder continuity in time gives a bounded spatial Hölder norm on a compact interval. -/
 lemma dh_holder_uniform {a b θ : ℝ} {F : ℝ → KFun Ω}
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, holderNorm Ω θ (ambient Ω (F s)) ≤ B := by
  classical
  let W (s : ℝ) := holderNorm Ω θ (ambient Ω (F s))
  have hW (s : ℝ) (hs : s ∈ Icc a b) : 0 ≤ W s := by
    dsimp only [W, holderNorm]
    exact add_nonneg (dh_sup_nonneg _) (le_csSup (hFθ.1 s hs) (Set.mem_insert 0 _))
  have hlocal (t : ↥(Icc a b)) : ∃ δ : ℝ, 0 < δ ∧
      ∀ s ∈ Icc a b, dist s (t : ℝ) < δ → W s ≤ 1 + W t := by
    obtain ⟨δ, hδ, hclose⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp (hFθ.2 t t.property) 1 zero_lt_one
    refine ⟨δ, hδ, ?_⟩
    intro s hs hd
    have h := hclose hs hd
    rw [Real.dist_eq, sub_zero] at h
    have htri := dh_holder_triangle (hFθ.1 s hs) (hFθ.1 t t.property)
    change W s ≤ holderNorm Ω θ (ambient Ω (F s - F t)) + W t at htri
    linarith only [htri, (le_abs_self _).trans_lt h]
  choose δ hδ hclose using hlocal
  have hcover : Icc a b ⊆ ⋃ t : ↥(Icc a b), Metric.ball (t : ℝ) (δ t) := by
    intro s hs
    exact mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hδ ⟨s, hs⟩)⟩
  obtain ⟨J, hJ⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : ↥(Icc a b) => Metric.ball (t : ℝ) (δ t)) (fun _ => Metric.isOpen_ball) hcover
  let B := ∑ t ∈ J, (1 + W t)
  have hb (t : ↥(Icc a b)) : 0 ≤ 1 + W t :=
    add_nonneg zero_le_one (hW t t.property)
  refine ⟨B, Finset.sum_nonneg (fun t _ => hb t), ?_⟩
  intro s hs
  have hmem := hJ hs
  simp only [mem_iUnion] at hmem
  obtain ⟨t, ht, hst⟩ := hmem
  exact (hclose t s hs (Metric.mem_ball.mp hst)).trans
    (Finset.single_le_sum (fun j _ => hb j) ht)
/-- A single all-positive-lag estimate controls both the spatial second jet
and the time derivative for spatially Hölder data. -/
 lemma dh_second_holder_all (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → ∀ f : KFun Ω,
      HolderFinite Ω θ (ambient Ω f) →
      c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ ≤
        C * (1 + r ^ (-(1 - θ / 2))) * holderNorm Ω θ (ambient Ω f) := by
  obtain ⟨C₀, hC₀, hsmall⟩ := heat_holder_second_estimate hn hΩ H hθ0 hθ1
  obtain ⟨C₁, hC₁, hlarge⟩ := heat_large_time_estimates hn hΩ H hθ0 hθ1
  refine ⟨C₀ + C₁, add_pos hC₀ hC₁, ?_⟩
  intro r hr f hf
  let W := holderNorm Ω θ (ambient Ω f)
  have hWf : ‖f‖ ≤ W := by
    unfold W holderNorm
    rw [(supNorm_ambient Ω f).2]
    exact le_add_of_nonneg_right (le_csSup hf (Set.mem_insert 0 _))
  have hW : 0 ≤ W := (norm_nonneg _).trans hWf
  have hp : 0 ≤ r ^ (-(1 - θ / 2)) := Real.rpow_nonneg hr.le _
  by_cases h : r ≤ 1
  · have he : -1 + θ / 2 = -(1 - θ / 2) := by ring
    have hb := hsmall r ⟨hr, h⟩ f hf
    rw [he] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (le_add_of_nonneg_right hC₁.le)
        (le_add_of_nonneg_left zero_le_one) hp (add_nonneg hC₀.le hC₁.le)) hW)
  · obtain ⟨hfin, hb⟩ := hlarge r (le_of_not_ge h) f
    have hnon : 0 ≤ c1HolderNorm Ω θ (ambient Ω (H.op r f)) := by
      unfold c1HolderNorm c1Norm
      exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _))
        (le_csSup hfin (Set.mem_insert 0 _))
    calc
      _ ≤ c2Norm Ω (ambient Ω (H.op r f)) + ‖H.dt r f‖ +
          c1HolderNorm Ω θ (ambient Ω (H.op r f)) := le_add_of_nonneg_right hnon
      _ ≤ C₁ * ‖f‖ := hb
      _ ≤ C₁ * W := mul_le_mul_of_nonneg_left hWf hC₁.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (calc
          C₁ = C₁ * 1 := (mul_one _).symm
          _ ≤ (C₀ + C₁) * (1 + r ^ (-(1 - θ / 2))) :=
            mul_le_mul (le_add_of_nonneg_left hC₀.le)
              (le_add_of_nonneg_right hp) zero_le_one (add_nonneg hC₀.le hC₁.le)) hW
/-- The second-jet lift depends continuously on positive lag and the varying input. -/
 lemma dh_secondHeat_cont {X : Type*} [TopologicalSpace X]
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {S : Set X} {r : X → ℝ} {f : X → KFun Ω}
    (hr : ContinuousOn r S) (hf : ContinuousOn f S) (hp : ∀ x ∈ S, 0 < r x) :
    ContinuousOn (fun x => dh_secondHeat hΩ H (r x) (f x)) S := by
  intro x hx
  let d := min 1 (r x / 2)
  have hd : 0 < d := lt_min zero_lt_one (by linarith only [hp x hx])
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdx : d < r x :=
    (min_le_right (1 : ℝ) (r x / 2)).trans_lt (by linarith only [hp x hx])
  let V : Set X := S ∩ {y | d < r y}
  have hVx : x ∈ V := ⟨hx, hdx⟩
  have hrt : Tendsto r (𝓝[S] x) (𝓝 (r x)) := hr x hx
  have hnear : {y | d < r y} ∈ 𝓝[S] x := hrt (Ioi_mem_nhds hdx)
  have hV : V ∈ 𝓝[S] x := inter_mem self_mem_nhdsWithin hnear
  have hsub : V ⊆ S := inter_subset_left
  have hrV : ContinuousOn r V := hr.mono hsub
  have hlag : ContinuousOn (fun y => r y - d) V := hrV.sub continuousOn_const
  have hmaps : MapsTo (fun y => r y - d) V (Ioi (0 : ℝ)) := by
    intro y hy
    have hdy : d < r y := hy.2
    exact sub_pos.mpr hdy
  have hOc : ContinuousOn (fun y => H.op (r y - d)) V :=
    H.spec.norm_continuous.comp' hlag hmaps
  have hc : ContinuousOn (fun y => H.op (r y - d) (f y)) V :=
    hOc.clm_apply (hf.mono hsub)
  have hloc : ContinuousOn (fun y => dh_secondHeat hΩ H (r y) (f y)) V := by
    apply ((dh_secondHeat_lip hn hΩ H ⟨hd, hd1⟩).comp_continuousOn hc).congr
    intro y hy
    have hdy : d < r y := hy.2
    have hry : 0 < r y := hd.trans hdy
    change dh_secondHeat hΩ H (r y) (f y) =
      dh_secondHeat hΩ H d (H.op (r y - d) (f y))
    apply dh_secondGraph_eq hΩ (dh_secondHeat_mem hΩ H hry (f y))
      (dh_secondHeat_mem hΩ H hd (H.op (r y - d) (f y)))
    rw [dh_secondHeat_fst hΩ H hry, dh_secondHeat_fst hΩ H hd]
    have he : d + (r y - d) = r y := by ring
    calc
      H.op (r y) (f y) = H.op (d + (r y - d)) (f y) := by rw [he]
      _ = H.op d (H.op (r y - d) (f y)) := by
        rw [H.spec.add d (r y - d) hd.le (sub_nonneg.mpr hdy.le),
          ContinuousLinearMap.comp_apply]
  exact (hloc x hVx).mono_of_mem_nhdsWithin hV
/-- The affine source time in the unit-interval parametrization. -/
 def dh_window_source (a t u : ℝ) : ℝ :=
  a + (t - a) * u
/-- The heat lag associated with the affine source time. -/
 def dh_window_lag (a t u : ℝ) : ℝ :=
  t - dh_window_source a t u
/-- Every interior point of the rescaled interval has a positive heat lag
and a source time in the original forcing interval. -/
 lemma dh_window_source_lag {a t b u : ℝ} (hat : a < t)
    (htb : t ≤ b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    dh_window_source a t u ∈ Icc a b ∧ 0 < dh_window_lag a t u := by
  have ht0 : 0 < t - a := sub_pos.mpr hat
  have hlt : (t - a) * u < t - a := by
    simpa only [mul_one] using mul_lt_mul_of_pos_left hu.2 ht0
  dsimp only [dh_window_source, dh_window_lag]
  exact ⟨⟨by linarith only [mul_pos ht0 hu.1], by linarith only [hlt, htb]⟩,
    by linarith only [hlt]⟩
/-- The rescaled scalar majorant on a closed positive-lag window. -/
 def dh_window_majorant (a a' b p C B : ℝ) (u : ℝ) : ℝ :=
  (b - a) * (C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p)) * B)
/-- The common majorant is integrable because its endpoint exponent is below one. -/
 lemma dh_window_majorant_integrable {a a' b p C B : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IntegrableOn (dh_window_majorant a a' b p C B) (Ioo (0 : ℝ) 1) := by
  have hpw : IntegrableOn (fun u : ℝ => (1 - u) ^ (-p)) (Ioo 0 1) volume := by
    have hβ := singularBeta_scaling (p := p) (q := 0) hp0 hp1
      (by norm_num) (by norm_num) zero_lt_one
    simpa only [neg_zero, Real.rpow_zero, mul_one] using hβ.1
  have hc : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      intervalIntegrable_const
  exact (((hc.add (hpw.const_mul ((a' - a) ^ (-p)))).const_mul C).mul_const B
    |>.const_mul (b - a))
/-- The affine Jacobian times the original lag majorant is bounded by the
common unit-interval majorant, uniformly on the closed window. -/
 lemma dh_window_majorant_le {a a' b p C B t u : ℝ}
    (haa' : a < a') (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
      dh_window_majorant a a' b p C B u := by
  have hd : 0 < a' - a := sub_pos.mpr haa'
  have ht0 : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have he : dh_window_lag a t u = (t - a) * (1 - u) := by
    unfold dh_window_lag dh_window_source
    ring
  have hrd : (a' - a) * (1 - u) ≤ dh_window_lag a t u := by
    rw [he]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_right ht.1 a)
      (sub_nonneg.mpr hu.2.le)
  have hpow : (dh_window_lag a t u) ^ (-p) ≤
      (a' - a) ^ (-p) * (1 - u) ^ (-p) := by
    rw [← Real.mul_rpow hd.le (sub_nonneg.mpr hu.2.le)]
    exact Real.rpow_le_rpow_of_nonpos (mul_pos hd (sub_pos.mpr hu.2))
      hrd (neg_nonpos.mpr hp0)
  let W : ℝ := C * (1 + (a' - a) ^ (-p) * (1 - u) ^ (-p))
  have hW : 0 ≤ W :=
    mul_nonneg hC (add_nonneg zero_le_one
      (mul_nonneg (Real.rpow_nonneg hd.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _)))
  have hb : C * (1 + (dh_window_lag a t u) ^ (-p)) * B ≤ W * B :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) hpow) hC) hB
  change (t - a) * (C * (1 + (dh_window_lag a t u) ^ (-p)) * B) ≤
    (b - a) * (W * B)
  exact (mul_le_mul_of_nonneg_left hb ht0.le).trans
    (mul_le_mul_of_nonneg_right (sub_le_sub_right ht.2 a) (mul_nonneg hW hB))
/-- The unit-interval integrand for a two-time kernel, including the
Jacobian of the affine change of variables. -/
 def dh_window_scaled {Y : Type*} [SMul ℝ Y]
    (a : ℝ) (K : ℝ → ℝ → Y) (t u : ℝ) : Y :=
  (t - a) • K (dh_window_lag a t u) (dh_window_source a t u)
/-- For a fixed outer time the rescaled kernel is continuous in source time.
The scalar multiplication is elaborated in an abstract normed space. -/
 lemma dh_window_scaled_cont_source {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b t : ℝ} (hat : a < t) (htb : t ≤ b) (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (dh_window_scaled a K t) (Ioo (0 : ℝ) 1) := by
  have hm : Continuous (fun u : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun u : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Ioo 0 1) :=
    hK.comp' hm.continuousOn (fun u hu =>
      ⟨(dh_window_source_lag hat htb hu).2, (dh_window_source_lag hat htb hu).1⟩)
  have hc : ContinuousOn (fun _ : ℝ => t - a) (Ioo (0 : ℝ) 1) :=
    continuousOn_const
  exact hc.smul hA
/-- At an interior rescaled source coordinate the kernel is continuous
in the outer time throughout the positive-lag window. -/
 lemma dh_window_scaled_cont_time {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b u : ℝ} (haa' : a < a') (hu : u ∈ Ioo (0 : ℝ) 1)
    (K : ℝ → ℝ → Y)
    (hK : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b)) :
    ContinuousOn (fun t => dh_window_scaled a K t u) (Icc a' b) := by
  have hm : Continuous (fun t : ℝ =>
      (dh_window_lag a t u, dh_window_source a t u)) := by
    unfold dh_window_lag dh_window_source
    fun_prop
  have hA : ContinuousOn
      (fun t : ℝ => K (dh_window_lag a t u) (dh_window_source a t u))
      (Icc a' b) := by
    apply hK.comp' hm.continuousOn
    intro t ht
    have hv := dh_window_source_lag (haa'.trans_le ht.1) ht.2 hu
    exact ⟨hv.2, hv.1⟩
  have hc : ContinuousOn (fun t : ℝ => t - a) (Icc a' b) :=
    (continuous_id.sub continuous_const).continuousOn
  exact hc.smul hA
/-- A bound on a two-time kernel implies the integrable uniform bound on
its rescaled integrand. -/
 lemma dh_window_scaled_norm_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hK : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B)
    {t u : ℝ} (ht : t ∈ Icc a' b) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ‖dh_window_scaled a K t u‖ ≤ dh_window_majorant a a' b p C B u := by
  have hat : a < t := haa'.trans_le ht.1
  obtain ⟨hv, hr⟩ := dh_window_source_lag hat ht.2 hu
  unfold dh_window_scaled
  rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr hat).le]
  exact (mul_le_mul_of_nonneg_left
    (hK (dh_window_lag a t u) hr (dh_window_source a t u) hv)
    (sub_pos.mpr hat).le).trans (dh_window_majorant_le haa' hp0 hC hB ht hu)
/-- Dominated convergence for the rescaled Bochner integral in an abstract
Banach space. The individual integrals are also absolutely integrable. -/
 lemma dh_window_integral_data {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (K : ℝ → ℝ → Y)
    (hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b))
    (hKb : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖K r s‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b, IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : Y))
        (Icc a' b) := by
  let : SecondCountableTopologyEither ℝ Y :=
    ⟨Or.inl (inferInstance : SecondCountableTopology ℝ)⟩
  let S : Set ℝ := Ioo 0 1
  let I : Set ℝ := Icc a' b
  let G : ℝ → ℝ → Y := dh_window_scaled a K
  let M : ℝ → ℝ := dh_window_majorant a a' b p C B
  have hMi : IntegrableOn M S volume := dh_window_majorant_integrable hp0 hp1
  have hGc (t : ℝ) (ht : t ∈ I) : ContinuousOn (G t) S :=
    dh_window_scaled_cont_source (haa'.trans_le ht.1) ht.2 K hKc
  have hGtc (u : ℝ) (hu : u ∈ S) : ContinuousOn (fun t => G t u) I :=
    dh_window_scaled_cont_time haa' hu K hKc
  have hcontrol (t : ℝ) (ht : t ∈ I) (u : ℝ) (hu : u ∈ S) :
      ‖G t u‖ ≤ M u :=
    dh_window_scaled_norm_le haa' hp0 hC hB K hKb ht hu
  have hmeas (t : ℝ) (ht : t ∈ I) :
      AEStronglyMeasurable (G t) (volume.restrict S) :=
    (hGc t ht).aestronglyMeasurable measurableSet_Ioo
  have hdom (t : ℝ) (ht : t ∈ I) :
      ∀ᵐ u ∂(volume.restrict S), ‖G t u‖ ≤ M u :=
    ae_restrict_of_forall_mem measurableSet_Ioo (hcontrol t ht)
  change (∀ t ∈ I, IntegrableOn (G t) S) ∧
    ContinuousOn (fun t => (∫ u in S, G t u : Y)) I
  refine ⟨fun t ht => hMi.mono' (hmeas t ht) (hdom t ht), ?_⟩
  exact continuousOn_of_dominated hmeas hdom hMi
    (ae_restrict_of_forall_mem measurableSet_Ioo hGtc)
/-- Undoing the affine rescaling recovers the moving-endpoint integral. -/
 lemma dh_window_scaled_integral_eq {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (K : ℝ → ℝ → Y) {a t : ℝ} (hat : a < t) :
    ((∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u) : Y) =
      ∫ s in Ioo a t, K (t - s) s := by
  unfold dh_window_scaled dh_window_lag dh_window_source
  rw [integral_smul]
  exact (dh_affine_rescale (fun s => K (t - s) s) hat).symm
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_firstTraceComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousAdd
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondContinuousSMul
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondNormedSpace
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondPairComplete
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondSeminormedGroup
attribute [local instance] Chemotaxis.HigherDim.Existence.dh_window_secondTraceComplete
/-- The concrete second-order supremum norm is nonnegative. -/
 lemma dh_window_c2_nonneg (g : Scalar n) : 0 ≤ c2Norm Ω g := by
  unfold c2Norm c1Norm
  exact add_nonneg (add_nonneg (dh_sup_nonneg _) (dh_sup_nonneg _)) (dh_sup_nonneg _)
/-- Uniform Hölder bounds on the forcing yield a common pointwise estimate
for the spatial heat lift and the time derivative. -/
 lemma dh_window_forcing_bounds
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a b θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {F : ℝ → KFun Ω} (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
        ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B ∧
        ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-(1 - θ / 2))) * B := by
  obtain ⟨C, hC, hheat⟩ := dh_second_holder_all hn hΩ H hθ0 hθ1
  obtain ⟨B, hB, hFb⟩ := dh_holder_uniform hFθ
  refine ⟨C, B, hC.le, hB, ?_⟩
  intro r hr s hs
  have hb : c2Norm Ω (ambient Ω (H.op r (F s))) + ‖H.dt r (F s)‖ ≤
      C * (1 + r ^ (-(1 - θ / 2))) * B :=
    (hheat r hr (F s) (hFθ.1 s hs)).trans
      (mul_le_mul_of_nonneg_left (hFb s hs)
        (mul_nonneg hC.le (add_nonneg zero_le_one (Real.rpow_nonneg hr.le _))))
  have hnon : 0 ≤ c2Norm Ω (ambient Ω (H.op r (F s))) := dh_window_c2_nonneg _
  exact ⟨(dh_secondHeat_norm hΩ H hr (F s)).trans
      ((le_add_of_nonneg_right (norm_nonneg _)).trans hb),
    (le_add_of_nonneg_left hnon).trans hb⟩
/-- The time derivative kernel is integrable on the original moving interval. -/
 lemma dh_window_dt_integrable (H : NeumannHeat Ω φ)
    {a b p C B t : ℝ} (hat : a < t) (htb : t ≤ b) (hp1 : p < 1)
    (F : ℝ → KFun Ω) (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) := by
  have hpow : IntervalIntegrable (fun s : ℝ => (t - s) ^ (-p)) volume a t := by
    have h : IntervalIntegrable (fun u : ℝ => u ^ (-p)) volume (t - t) (t - a) :=
      Chemotaxis.PDE.rpow_neg_intervalIntegrable hp1
    simpa only [sub_sub_cancel] using (h.comp_sub_left t).symm
  have hc : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a t :=
    intervalIntegrable_const
  have hMi : IntegrableOn (fun s : ℝ => C * (1 + (t - s) ^ (-p)) * B)
      (Ioo a t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mp
      (((hc.add hpow).const_mul C).mul_const B)
  have hDc : ContinuousOn (fun s => (H.dt (t - s) (F s) : KFun Ω)) (Ioo a t) :=
    (H.spec.dt_continuous.comp' (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => sub_pos.mpr hs.2)).clm_apply
        (hFc.mono (fun _ hs => ⟨hs.1.le, hs.2.le.trans htb⟩))
  exact hMi.mono' (hDc.aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs =>
      hpoint (t - s) (sub_pos.mpr hs.2) s ⟨hs.1.le, hs.2.le.trans htb⟩)
/-- The spatial heat-jet kernel after affine rescaling, with its target
type fixed before introducing the Bochner integral. -/
 def dh_window_secondIntegrand
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t u : ℝ) : dh_SecondPair Ω :=
  dh_window_scaled (Y := dh_SecondPair Ω) a
    (fun r s => dh_secondHeat hΩ H r (F s)) t u
/-- The integrated spatial heat-jet trace on the unit interval. -/
 def dh_window_secondIntegral
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (a : ℝ) (F : ℝ → KFun Ω) (t : ℝ) : dh_SecondPair Ω :=
  ∫ u in Ioo (0 : ℝ) 1, dh_window_secondIntegrand hΩ H a F t u
/-- The spatial heat-jet integral has an integrable integrand and depends
continuously on outer time. -/
 lemma dh_window_second_data
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    (∀ t ∈ Icc a' b,
      IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) ∧
      ContinuousOn (dh_window_secondIntegral hΩ H a F) (Icc a' b) := by
  let K : ℝ → ℝ → dh_SecondPair Ω := fun r s => dh_secondHeat hΩ H r (F s)
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    dh_secondHeat_cont hn hΩ H continuous_fst.continuousOn
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
      (fun _ hz => hz.1)
  change (∀ t ∈ Icc a' b,
    IntegrableOn (dh_window_scaled a K t) (Ioo 0 1)) ∧
      ContinuousOn
        (fun t => (∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u : dh_SecondPair Ω))
        (Icc a' b)
  exact dh_window_integral_data (Y := dh_SecondPair Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
/-- The integral of the compatible spatial jet remains in the closed
convex Neumann graph. -/
 lemma dh_window_second_mem
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    dh_window_secondIntegral hΩ H a F t ∈ dh_secondGraph Ω φ := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let : IsProbabilityMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    simp [S, Real.volume_Ioo]⟩
  have hae : ∀ᵐ u ∂(volume.restrict S), G u ∈ dh_secondGraph Ω φ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
    intro u hu
    have hr : 0 < dh_window_lag a t u :=
      (dh_window_source_lag hat (le_refl t) hu).2
    change (t - a) • dh_secondHeat hΩ H (dh_window_lag a t u)
      (F (dh_window_source a t u)) ∈ dh_secondGraph Ω φ
    exact dh_secondGraph_smul hΩ (t - a) (dh_secondHeat_mem hΩ H hr _)
  change ((∫ u in S, G u) : dh_SecondPair Ω) ∈ dh_secondGraph Ω φ
  exact (dh_secondGraph_convex hΩ).integral_mem (dh_secondGraph_closed hΩ) hae hi
/-- Projecting the integrated compatible jet onto its value gives the
original Duhamel integral. -/
 lemma dh_window_second_value
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a t : ℝ} (hat : a < t) (F : ℝ → KFun Ω)
    (hi : IntegrableOn (dh_window_secondIntegrand hΩ H a F t) (Ioo 0 1)) :
    (dh_window_secondIntegral hΩ H a F t).1.1 = duhamelFrom H a F t := by
  let S : Set ℝ := Ioo 0 1
  let G : ℝ → dh_SecondPair Ω := dh_window_secondIntegrand hΩ H a F t
  let L : dh_SecondPair Ω →L[ℝ] KFun Ω :=
    (ContinuousLinearMap.fst ℝ (KFun Ω)
      (BoundedContinuousFunction (↥(closure Ω)) (E n →L[ℝ] ℝ))).comp
        (ContinuousLinearMap.fst ℝ (dh_FirstPair Ω) (dh_SecondTrace Ω))
  change L ((∫ u in S, G u) : dh_SecondPair Ω) = _
  have hGi : IntegrableOn G S := hi
  calc
    _ = ∫ u in S, L (G u) := (L.integral_comp_comm hGi).symm
    _ = ∫ u in S, (t - a) •
        H.op (dh_window_lag a t u) (F (dh_window_source a t u)) := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro u hu
      have hr : 0 < dh_window_lag a t u :=
        (dh_window_source_lag hat (le_refl t) hu).2
      change (t - a) • (dh_secondHeat hΩ H (dh_window_lag a t u)
        (F (dh_window_source a t u))).1.1 = _
      rw [dh_secondHeat_fst hΩ H hr]
    _ = _ := dh_window_scaled_integral_eq (Y := KFun Ω)
      (fun r s => H.op r (F s)) hat
/-- A continuous path in the compatible second-jet graph gives a
classical Neumann path in the concrete second-order norm. -/
 lemma dh_window_graph_regular (hΩ : IsSmoothBoundedDomain Ω φ)
    {I : Set ℝ} (P : ℝ → dh_SecondPair Ω) (U : ℝ → KFun Ω)
    (hPc : ContinuousOn P I)
    (hPmem : ∀ t ∈ I, P t ∈ dh_secondGraph Ω φ)
    (hPval : ∀ t ∈ I, (P t).1.1 = U t) :
    C2TimeContinuous Ω I U ∧ ∀ t ∈ I, NeumannBC Ω φ (ambient Ω (U t)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).2.1
  · intro t ht
    have hl : Tendsto (fun s => ‖P s - P t‖) (𝓝[I] t) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hPc t ht)
    have hlim : Tendsto (fun s => 3 * ‖P s - P t‖) (𝓝[I] t) (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hl
    apply squeeze_zero' (Eventually.of_forall fun s => dh_window_c2_nonneg
      (ambient Ω (U s - U t))) ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hb := (dh_secondGraph_dist hΩ (hPmem s hs) (hPmem t ht)).1
    rw [hPval s hs, hPval t ht, dist_eq_norm] at hb
    exact hb
  · intro t ht
    rw [← hPval t ht]
    exact (hPmem t ht).1.2.1
/-- Adding the homogeneous heat lift to the integrated forcing gives the
classical Neumann evolution on the window. -/
 lemma dh_window_spatial_regular
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  let Q : ℝ → dh_SecondPair Ω := dh_window_secondIntegral hΩ H a F
  let P : ℝ → dh_SecondPair Ω := fun t => dh_secondHeat hΩ H (t - a) h + Q t
  let I : Set ℝ := Icc a' b
  obtain ⟨hGi, hQc⟩ := dh_window_second_data hn hΩ H haa' hp0 hp1 hC hB F hFc hpoint
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hPc : ContinuousOn P I :=
    (dh_secondHeat_cont hn hΩ H (continuous_id.sub continuous_const).continuousOn
      continuousOn_const htpos).add hQc
  have hPmem (t : ℝ) (ht : t ∈ I) : P t ∈ dh_secondGraph Ω φ :=
    dh_secondGraph_add hΩ (dh_secondHeat_mem hΩ H (htpos t ht) h)
      (dh_window_second_mem hΩ H (haa'.trans_le ht.1) F (hGi t ht))
  have hPval (t : ℝ) (ht : t ∈ I) : (P t).1.1 = evolutionFrom H a h F t := by
    have hQval : (Q t).1.1 = duhamelFrom H a F t :=
      dh_window_second_value hΩ H (haa'.trans_le ht.1) F (hGi t ht)
    change (dh_secondHeat hΩ H (t - a) h).1.1 + (Q t).1.1 = _
    rw [dh_secondHeat_fst hΩ H (htpos t ht), hQval]
    rfl
  exact dh_window_graph_regular hΩ P (evolutionFrom H a h F) hPc hPmem hPval
/-- The time derivative integral is continuous by the same scalar majorant
as the spatial jet integral, with the scalar-function Banach target. -/
 lemma dh_window_derivative_continuous
    (H : NeumannHeat Ω φ)
    {a a' b p C B : ℝ} (haa' : a < a') (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hpoint : ∀ r : ℝ, 0 < r → ∀ s ∈ Icc a b,
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B) :
    ContinuousOn (evolutionDerivative H a h F) (Icc a' b) := by
  let K : ℝ → ℝ → KFun Ω := fun r s => H.dt r (F s)
  let I : Set ℝ := Icc a' b
  let R : ℝ → KFun Ω := fun t => ∫ u in Ioo (0 : ℝ) 1, dh_window_scaled a K t u
  have hKc : ContinuousOn (fun z : ℝ × ℝ => K z.1 z.2)
      (Ioi (0 : ℝ) ×ˢ Icc a b) :=
    (H.spec.dt_continuous.comp' continuous_fst.continuousOn
      (fun _ hz => hz.1)).clm_apply
      (hFc.comp' continuous_snd.continuousOn (fun _ hz => hz.2))
  obtain ⟨_, hRc⟩ := dh_window_integral_data (Y := KFun Ω)
    haa' hp0 hp1 hC hB K hKc hpoint
  have hRc' : ContinuousOn R I := hRc
  have htpos (t : ℝ) (ht : t ∈ I) : 0 < t - a := sub_pos.mpr (haa'.trans_le ht.1)
  have hRval (t : ℝ) (ht : t ∈ I) :
      R t = ∫ s in Ioo a t, H.dt (t - s) (F s) :=
    dh_window_scaled_integral_eq (Y := KFun Ω) K (haa'.trans_le ht.1)
  have hc : ContinuousOn (fun t => H.dt (t - a) h) I :=
    (H.spec.dt_continuous.comp' (continuous_id.sub continuous_const).continuousOn
      htpos).clm_apply continuousOn_const
  apply ((hc.add (hFc.mono (fun _ ht => ⟨haa'.le.trans ht.1, ht.2⟩))).add hRc').congr
  intro t ht
  change evolutionDerivative H a h F t = H.dt (t - a) h + F t + R t
  rw [hRval t ht, evolutionDerivative]
/-- On every closed positive-time window the spatial and time jet integrals
are continuous, using the same integrable majorant on the rescaled interval. -/
 lemma dh_classical_window
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (_ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Icc a' b, IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
      C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
      ContinuousOn (evolutionDerivative H a h F) (Icc a' b) ∧
      ∀ t ∈ Icc a' b, NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨C, B, hC, hB, hpoint⟩ := dh_window_forcing_bounds hn hΩ H hθ0 hθ1 hFθ
  let p : ℝ := 1 - θ / 2
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith only [hθ1]
  have hp1 : p < 1 := by dsimp only [p]; linarith only [hθ0]
  have hsp (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖dh_secondHeat hΩ H r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).1
  have hdt (r : ℝ) (hr : 0 < r) (s : ℝ) (hs : s ∈ Icc a b) :
      ‖H.dt r (F s)‖ ≤ C * (1 + r ^ (-p)) * B :=
    (hpoint r hr s hs).2
  obtain ⟨hC2, hbc⟩ :=
    dh_window_spatial_regular hn hΩ H haa' hp0 hp1 hC hB h F hFc hsp
  exact ⟨fun t ht => dh_window_dt_integrable H (haa'.trans_le ht.1) ht.2 hp1 F hFc hdt,
    hC2, dh_window_derivative_continuous H haa' hp0 hp1 hC hB h F hFc hdt, hbc⟩
/-- H06: spatial Hölder continuity makes the derivative integral genuinely
Bochner integrable and gives continuous second spatial derivatives. -/
theorem evolution_classical_upgrade
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ)
    {a a' b θ : ℝ} (haa' : a < a') (ha'b : a' < b)
    (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (h : KFun Ω) (F : ℝ → KFun Ω)
    (hFc : ContinuousOn F (Icc a b))
    (hFθ : HolderTimeContinuous Ω θ (Icc a b) F) :
    (∀ t ∈ Ioc a b,
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t)) ∧
    C2TimeContinuous Ω (Icc a' b) (evolutionFrom H a h F) ∧
    ContinuousOn (evolutionDerivative H a h F) (Ioc a b) ∧
    ∀ t ∈ Icc a' b,
      NeumannBC Ω φ (ambient Ω (evolutionFrom H a h F t)) := by
  obtain ⟨_, hC2, _, hbc⟩ :=
    dh_classical_window hn hΩ H haa' ha'b hθ0 hθ1 h F hFc hFθ
  have hlocal (t : ℝ) (ht : t ∈ Ioc a b) :
      let c := (a + t) / 2
      IntegrableOn (fun s => H.dt (t - s) (F s)) (Ioo a t) ∧
        ContinuousOn (evolutionDerivative H a h F) (Icc c b) := by
    dsimp only
    let c := (a + t) / 2
    have hac : a < c := by dsimp only [c]; linarith only [ht.1]
    have hct : c < t := by dsimp only [c]; linarith only [ht.1]
    obtain ⟨hi, _, hc, _⟩ :=
      dh_classical_window hn hΩ H hac (hct.trans_le ht.2) hθ0 hθ1 h F hFc hFθ
    exact ⟨hi t ⟨hct.le, ht.2⟩, hc⟩
  refine ⟨fun t ht => (hlocal t ht).1, hC2, ?_, hbc⟩
  intro t ht
  let c := (a + t) / 2
  have hct : c < t := by dsimp only [c]; linarith only [ht.1]
  have hc : ContinuousOn (evolutionDerivative H a h F) (Icc c b) := (hlocal t ht).2
  apply (hc t ⟨hct.le, ht.2⟩).mono_of_mem_nhdsWithin
  have hnear : Ioi c ∈ 𝓝[Ioc a b] t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hct)
  filter_upwards [self_mem_nhdsWithin, hnear] with s hs hs'
  exact ⟨(show c < s from hs').le, hs.2⟩
/-- H07: time slicing of Duhamel under the weighted forcing hypothesis.
This identity precedes, and does not require, classical lifting. -/
theorem evolution_restart
    (H : NeumannHeat Ω φ)
    {F : ℝ → KFun Ω} {τ A B a t : ℝ}
    (_hτ : 0 < τ) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (hFc : ContinuousOn F (Ioc 0 τ))
    (hF : ∀ s ∈ Ioc 0 τ, ‖F s‖ ≤ A * s ^ (-(1 / 2 : ℝ)) + B)
    (ha : 0 ≤ a) (hat : a < t) (htτ : t ≤ τ) (h : KFun Ω) :
    evolutionFrom H 0 h F t =
      H.op (t - a) (evolutionFrom H 0 h F a) + duhamelFrom H a F t := by
  have ht : 0 < t := ha.trans_lt hat
  let G : ℝ → KFun Ω := fun s => H.op (t - s) (F s)
  have hi : IntegrableOn G (Ioo 0 t) volume :=
    (dh_value_integrable_bound H hFc hF ⟨ht, htτ⟩).1
  have hil : IntegrableOn G (Ioo 0 a) volume :=
    hi.mono_set (fun _ hs => ⟨hs.1, hs.2.trans hat⟩)
  have hir : IntegrableOn G (Ioo a t) volume :=
    hi.mono_set (fun _ hs => ⟨ha.trans_lt hs.1, hs.2⟩)
  have hsplit :
      (∫ s in Ioo 0 a, G s) + (∫ s in Ioo a t, G s) = ∫ s in Ioo 0 t, G s := by
    have hl := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr hil
    have hr := (intervalIntegrable_iff_integrableOn_Ioo_of_le hat.le).mpr hir
    have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) hl hr
    simpa only [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le hat.le,
      intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] using he
  have hia : IntegrableOn (fun s => H.op (a - s) (F s)) (Ioo 0 a) volume := by
    rcases eq_or_lt_of_le ha with hzero | hapos
    · subst a
      simp
    · exact (dh_value_integrable_bound H hFc hF ⟨hapos, hat.le.trans htτ⟩).1
  have hprefix : (∫ s in Ioo 0 a, G s) =
      H.op (t - a) (duhamelFrom H 0 F a) := by
    calc
      _ = ∫ s in Ioo 0 a, H.op (t - a) (H.op (a - s) (F s)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro s hs
        have he : t - a + (a - s) = t - s := by ring
        change H.op (t - s) (F s) = H.op (t - a) (H.op (a - s) (F s))
        calc
          _ = H.op (t - a + (a - s)) (F s) := by rw [he]
          _ = _ := by
            rw [H.spec.add (t - a) (a - s) (sub_nonneg.mpr hat.le)
              (sub_nonneg.mpr hs.2.le), ContinuousLinearMap.comp_apply]
      _ = _ := (H.op (t - a)).integral_comp_comm hia
  have hlin : H.op t h = H.op (t - a) (H.op a h) := by
    have he : t - a + a = t := sub_add_cancel t a
    calc
      _ = H.op (t - a + a) h := by rw [he]
      _ = _ := by
        rw [H.spec.add (t - a) a (sub_nonneg.mpr hat.le) ha,
          ContinuousLinearMap.comp_apply]
  unfold evolutionFrom
  simp only [sub_zero, map_add]
  change H.op t h + (∫ s in Ioo 0 t, G s) =
    H.op (t - a) (H.op a h) + H.op (t - a) (duhamelFrom H 0 F a) +
      (∫ s in Ioo a t, G s)
  rw [← hsplit, hprefix, hlin, ← add_assoc]
end Chemotaxis.HigherDim.Existence
end
end

section
open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- In the interior the closure gradient is the ordinary gradient. -/
 lemma nl_grad_interior (hΩ : IsSmoothBoundedDomain Ω φ)
    (u : Scalar n) {x : E n} (hx : x ∈ Ω) :
    gradWithin Ω u x = gradient u x := by
  rw [nl_grad_eq, dWithin_eq_fderiv hΩ.isOpen u hx, gradient]
/-- N03: the flux expansion is the exact nonlinear forcing in the interior. -/
theorem nonlinear_flux_expansion (_hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {f : KFun Ω} (hf : PositiveC1Slice f)
    (hv : IsSignal Ω φ P (ambient Ω f) (ambient Ω (signalValue H P f)))
    {x : E n} (hx : x ∈ Ω) :
    -P.χ * divergence
      (fun y => ambient Ω f y ^ P.m •
        signalField P (ambient Ω (signalValue H P f)) y) x +
      ambient Ω f x * (P.a - P.b * ambient Ω f x ^ P.α) =
        rawNonlinearForcing H P f x := by
  let u := ambient Ω f
  let v := ambient Ω (signalValue H P f)
  have hux : 0 < u x := by
    dsimp only [u]
    rw [ambient_apply f (subset_closure hx)]
    exact hf.2 ⟨x, subset_closure hx⟩
  have hvx : 0 ≤ v x := by
    dsimp only [v]
    rw [ambient_apply _ (subset_closure hx)]
    exact nl_signal_nonneg H P f ⟨x, subset_closure hx⟩
  have hbase : 1 + v x ≠ 0 := ne_of_gt (by linarith only [hvx])
  have hdu : DifferentiableAt ℝ u x :=
    (hf.1.1.contDiffAt (closure_nhds hΩ hx)).differentiableAt (by norm_num)
  have hpow : HasFDerivAt (fun y => u y ^ P.m)
      ((P.m * u x ^ (P.m - 1)) • fderiv ℝ u x) x :=
    hdu.hasFDerivAt.rpow_const (Or.inl hux.ne')
  have hdiv := divergence_smul_of_hasFDerivAt hpow
    (signalField_differentiableAt (P := P) hΩ hv.contDiffOn hx hbase)
  have hs : divergence (signalField P v) x = signalDivergence P u v x := by
    rw [signalField_divergence_eq (P := P) hΩ hv.contDiffOn hx hbase]
    have hl : Δ v x = P.μ * v x - P.ν * u x ^ P.γ := by
      have he : 0 = Δ v x - P.μ * v x + P.ν * u x ^ P.γ := hv.equation x hx
      linarith only [he]
    rw [signalDivergence, hl]
  have hg : fderiv ℝ u x (signalField P v x) =
      (1 + v x) ^ (-P.β) * inner ℝ (gradient v x) (gradient u x) := by
    rw [← inner_gradient_eq_fderiv, signalField, real_inner_smul_right,
      real_inner_comm (gradient u x) (gradient v x)]
  change -P.χ * divergence (fun y => u y ^ P.m • signalField P v y) x +
    u x * (P.a - P.b * u x ^ P.α) = _
  rw [hdiv, hs]
  change -P.χ * (u x ^ P.m * signalDivergence P u v x +
    (P.m * u x ^ (P.m - 1)) * fderiv ℝ u x (signalField P v x)) +
    u x * (P.a - P.b * u x ^ P.α) = _
  rw [hg]
  unfold rawNonlinearForcing driftValue reactionValue signalDivergence
  simp only [nl_grad_interior hΩ _ hx, real_inner_smul_left]
  change -P.χ * (u x ^ P.m *
    ((1 + v x) ^ (-P.β) * (P.μ * v x - P.ν * u x ^ P.γ) -
      P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2) +
    P.m * u x ^ (P.m - 1) * ((1 + v x) ^ (-P.β) *
      inner ℝ (gradient v x) (gradient u x))) +
    u x * (P.a - P.b * u x ^ P.α) =
    (-P.χ * P.m * u x ^ (P.m - 1) * (1 + v x) ^ (-P.β)) *
      inner ℝ (gradient v x) (gradient u x) +
    (-P.χ * u x ^ P.m *
      ((1 + v x) ^ (-P.β) * (P.μ * v x - P.ν * u x ^ P.γ) -
        P.β * (1 + v x) ^ (-P.β - 1) * ‖gradient v x‖ ^ 2) +
      u x * (P.a - P.b * u x ^ P.α))
  ring
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Compact initial prefixes lie in a common positive value band. -/
theorem mild_prefix_band
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 ≤ S) (hST : S < T) :
    ∃ δ M : ℝ, 0 < δ ∧ δ ≤ M ∧
      ∀ t ∈ Icc 0 S, InValueBand δ M (U t) := by
  let : CompactSpace (↥(closure Ω)) :=
    isCompact_iff_compactSpace.mp (compact_closure hΩ)
  let K : Set (ℝ × ↥(closure Ω)) := Icc 0 S ×ˢ univ
  let F : ℝ × ↥(closure Ω) → ℝ := fun p => U p.1 p.2
  have hsub : Icc 0 S ⊆ Ico 0 T := by
    intro t ht
    exact ⟨ht.1, ht.2.trans_lt hST⟩
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  obtain ⟨x₀, hx₀⟩ := domain_nonempty hΩ
  have hKn : K.Nonempty :=
    ⟨(0, ⟨x₀, subset_closure hx₀⟩), ⟨⟨le_rfl, hS⟩, mem_univ _⟩⟩
  have hF : ContinuousOn F K := by
    have hfst : ContinuousOn (fun p : ℝ × ↥(closure Ω) => U p.1) K :=
      (hU.continuous.mono hsub).comp continuous_fst.continuousOn
        (fun p hp => hp.1)
    exact hfst.eval continuous_snd.continuousOn
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKn hF
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn hKn hF
  have hpos : 0 < F p := hU.positive p.1 (hsub hp.1) p.2
  refine ⟨F p, F q, hpos, isMinOn_iff.mp hmin q hq, ?_⟩
  intro t ht x
  have htx : (t, x) ∈ K := ⟨ht, mem_univ _⟩
  exact ⟨isMinOn_iff.mp hmin (t, x) htx, isMaxOn_iff.mp hmax (t, x) htx⟩
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
open InnerProductSpace
open scoped BigOperators
/-- The concrete supremum bounds every norm on the closure when it is finite. -/
 lemma mc_point_le_sup {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) {x : E n} (hx : x ∈ closure Ω) :
    ‖F x‖ ≤ supNorm Ω F := by
  change ‖F x‖ ≤ sSup (normValues Ω F)
  apply le_csSup hF
  exact Set.mem_insert_iff.mpr (Or.inr ⟨x, hx, rfl⟩)
/-- The insertion of zero makes each finite concrete supremum nonnegative. -/
 lemma mc_sup_nonneg {Y : Type*} [NormedAddCommGroup Y]
    {F : E n → Y} (hF : ValuesBounded Ω F) : 0 ≤ supNorm Ω F := by
  change 0 ≤ sSup (normValues Ω F)
  exact le_csSup hF (by simp [normValues])
/-- Differences of bounded fields are bounded, so their concrete suprema apply pointwise. -/
 lemma mc_point_sub_le {Y : Type*} [NormedAddCommGroup Y]
    {F G : E n → Y} (hF : ValuesBounded Ω F) (hG : ValuesBounded Ω G)
    {x : E n} (hx : x ∈ closure Ω) :
    ‖F x - G x‖ ≤ supNorm Ω (fun y => F y - G y) := by
  have hbd : ValuesBounded Ω (fun y => F y - G y) := by
    change BddAbove (normValues Ω (fun y => F y - G y))
    refine ⟨supNorm Ω F + supNorm Ω G, ?_⟩
    intro r hr
    change r ∈ insert 0 {q | ∃ y ∈ closure Ω, q = ‖F y - G y‖} at hr
    rcases Set.mem_insert_iff.mp hr with h0 | hrest
    · rw [h0]
      exact add_nonneg (mc_sup_nonneg hF) (mc_sup_nonneg hG)
    · rcases hrest with ⟨y, hy, rfl⟩
      exact (norm_sub_le _ _).trans
        (add_le_add (mc_point_le_sup hF hy) (mc_point_le_sup hG hy))
  exact mc_point_le_sup hbd hx
/-- A dimension-dependent bound for the finite sum defining the within gradient. -/
 noncomputable def mcGradFactor (n : ℕ) : ℝ :=
  ∑ i : Fin n, ‖basisVector i‖ * ‖basisVector i‖
/-- The finite-dimensional gradient factor is nonnegative. -/
 lemma mc_gradFactor_nonneg (n : ℕ) : 0 ≤ mcGradFactor n := by
  unfold mcGradFactor
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
/-- The first derivative trace controls the norm of the within gradient. -/
 lemma mc_grad_le {f : Scalar n}
    (hf : ValuesBounded Ω (dWithin Ω f)) {x : E n} (hx : x ∈ closure Ω) :
    ‖gradWithin Ω f x‖ ≤ supNorm Ω (dWithin Ω f) * mcGradFactor n := by
  have hD := mc_point_le_sup hf hx
  unfold gradWithin
  calc
    ‖∑ i : Fin n, (dWithin Ω f x (basisVector i)) • basisVector i‖ ≤
        ∑ i : Fin n, ‖(dWithin Ω f x (basisVector i)) • basisVector i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i : Fin n, supNorm Ω (dWithin Ω f) * (‖basisVector i‖ * ‖basisVector i‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      have h₁ := (dWithin Ω f x).le_opNorm (basisVector i)
      have h₂ := mul_le_mul_of_nonneg_right hD (norm_nonneg (basisVector i))
      have h₃ := mul_le_mul_of_nonneg_right (h₁.trans h₂) (norm_nonneg (basisVector i))
      simpa only [mul_assoc] using h₃
    _ = _ := by rw [mcGradFactor, Finset.mul_sum]
/-- Zero ambient representatives commute with subtraction, including outside the closure. -/
 lemma mc_ambient_sub (f g : KFun Ω) :
    ambient Ω (f - g) = ambient Ω f - ambient Ω g := by
  classical
  funext x
  by_cases hx : x ∈ closure Ω
  · simp [ambient, hx]
  · simp [ambient, hx]
/-- The difference of two first-order slices has the required finite derivative trace. -/
 lemma mc_c1_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) :
    C1Regular Ω (ambient Ω (f - g)) := by
  apply c1Regular_of_contDiffOn hΩ
  rw [mc_ambient_sub]
  exact hf.1.sub hg.1
/-- Unique within derivatives make the gradient linear on first-order slices. -/
 lemma mc_grad_sub (hΩ : IsSmoothBoundedDomain Ω φ)
    {f g : KFun Ω} (hf : C1Regular Ω (ambient Ω f))
    (hg : C1Regular Ω (ambient Ω g)) {x : E n} (hx : x ∈ closure Ω) :
    gradWithin Ω (ambient Ω (f - g)) x =
      gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x := by
  have hd : dWithin Ω (ambient Ω (f - g)) x =
      dWithin Ω (ambient Ω f) x - dWithin Ω (ambient Ω g) x := by
    rw [mc_ambient_sub]
    exact fderivWithin_sub (uniqueDiffOn_closure hΩ x hx)
      (hf.1.differentiableOn_one x hx) (hg.1.differentiableOn_one x hx)
  simp only [gradWithin, hd, _root_.sub_apply, sub_smul, Finset.sum_sub_distrib]
/-- The inner positive band is contained in the wider coefficient band. -/
 lemma mc_widen_band {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M)
    {f : KFun Ω} (hf : InValueBand δ M f) :
    InValueBand (δ / 2) (2 * M) f := by
  intro x
  have hx := hf x
  exact ⟨by linarith only [hδ, hx.1], by linarith only [hδ, hδM, hx.2]⟩
/-- The coefficient bounds give a forcing estimate linear in the first derivative norm. -/
 lemma mc_forcing_norm_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f : KFun Ω}
    (hf : PositiveC1Slice f) (hfB : InValueBand (δ / 2) (2 * M) f) :
    ‖nonlinearForcing H P f‖ ≤
      C.B0 * (supNorm Ω (dWithin Ω (ambient Ω f)) * mcGradFactor n) + C.C0 := by
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hC0 : 0 ≤ C.C0 := C.nonneg.2.1
  have hD0 := mc_sup_nonneg hf.1.2.2
  have hN := mc_gradFactor_nonneg n
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hc := C.bounds f hfB
  have hB := (mc_point_le_sup hc.1 hx).trans hc.2.2.1
  have hC := (mc_point_le_sup hc.2.1 hx).trans hc.2.2.2
  have hG := mc_grad_le hf.1.2.2 hx
  rw [nonlinearForcing_apply hn hΩ H P hf x, rawNonlinearForcing]
  calc
    ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x) +
        reactionValue H P f x‖ ≤
        ‖inner ℝ (driftValue H P f x) (gradWithin Ω (ambient Ω f) x)‖ +
          ‖reactionValue H P f x‖ := norm_add_le _ _
    _ ≤ _ := add_le_add
      ((norm_inner_le_norm _ _).trans (mul_le_mul hB hG (norm_nonneg _) hB0)) hC
/-- The forcing difference is controlled by the first-jet distance, with the second slice fixed. -/
 lemma mc_forcing_sub_le (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) {δ M : ℝ}
    (C : CoefficientBounds H P δ M) {f g : KFun Ω}
    (hf : PositiveC1Slice f) (hg : PositiveC1Slice g)
    (hfB : InValueBand (δ / 2) (2 * M) f)
    (hgB : InValueBand (δ / 2) (2 * M) g) :
    ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
      (C.B0 * mcGradFactor n +
        C.LB * (supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n) + C.LC) *
        c1Norm Ω (ambient Ω (f - g)) := by
  let D : ℝ := c1Norm Ω (ambient Ω (f - g))
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω g)) * mcGradFactor n
  have hreg := mc_c1_sub hΩ hf.1 hg.1
  have hvalue : ‖f - g‖ ≤ D := by
    have h := c1_controls_values hreg
    rw [(supNorm_ambient Ω (f - g)).2] at h
    exact h
  have hd : supNorm Ω (dWithin Ω (ambient Ω (f - g))) ≤ D := by
    change _ ≤ supNorm Ω (ambient Ω (f - g)) + _
    rw [(supNorm_ambient Ω (f - g)).2]
    linarith only [norm_nonneg (f - g)]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans hvalue
  have hN := mc_gradFactor_nonneg n
  have hJ0 : 0 ≤ J := mul_nonneg (mc_sup_nonneg hg.1.2.2) hN
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  have hLB : 0 ≤ C.LB := C.nonneg.2.2.1
  have hLC : 0 ≤ C.LC := C.nonneg.2.2.2
  change ‖nonlinearForcing H P f - nonlinearForcing H P g‖ ≤
    (C.B0 * mcGradFactor n + C.LB * J + C.LC) * D
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro x
  have hx : (x : E n) ∈ closure Ω := x.property
  have hcf := C.bounds f hfB
  have hcg := C.bounds g hgB
  have hdiff := C.differences f g hfB hgB
  let Bf := driftValue H P f x
  let Bg := driftValue H P g x
  let Gf := gradWithin Ω (ambient Ω f) x
  let Gg := gradWithin Ω (ambient Ω g) x
  let Rf := reactionValue H P f x
  let Rg := reactionValue H P g x
  have hBf : ‖Bf‖ ≤ C.B0 := (mc_point_le_sup hcf.1 hx).trans hcf.2.2.1
  have hBd : ‖Bf - Bg‖ ≤ C.LB * D :=
    ((mc_point_sub_le hcf.1 hcg.1 hx).trans hdiff.1).trans
      (mul_le_mul_of_nonneg_left hvalue hLB)
  have hRd : ‖Rf - Rg‖ ≤ C.LC * D :=
    ((mc_point_sub_le hcf.2.1 hcg.2.1 hx).trans hdiff.2).trans
      (mul_le_mul_of_nonneg_left hvalue hLC)
  have hGg : ‖Gg‖ ≤ J := mc_grad_le hg.1.2.2 hx
  have hGd : ‖Gf - Gg‖ ≤ D * mcGradFactor n := by
    change ‖gradWithin Ω (ambient Ω f) x - gradWithin Ω (ambient Ω g) x‖ ≤ _
    rw [← mc_grad_sub hΩ hf.1 hg.1 hx]
    exact (mc_grad_le hreg.2.2 hx).trans (mul_le_mul_of_nonneg_right hd hN)
  change ‖nonlinearForcing H P f x - nonlinearForcing H P g x‖ ≤ _
  rw [nonlinearForcing_apply hn hΩ H P hf x, nonlinearForcing_apply hn hΩ H P hg x]
  change ‖inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg)‖ ≤ _
  have heq : inner ℝ Bf Gf + Rf - (inner ℝ Bg Gg + Rg) =
      inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg) := by
    rw [inner_sub_right, inner_sub_left]
    ring
  rw [heq]
  calc
    ‖inner ℝ Bf (Gf - Gg) + inner ℝ (Bf - Bg) Gg + (Rf - Rg)‖ ≤
        ‖inner ℝ Bf (Gf - Gg)‖ + ‖inner ℝ (Bf - Bg) Gg‖ + ‖Rf - Rg‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C.B0 * (D * mcGradFactor n) + (C.LB * D) * J + C.LC * D := by
      exact add_le_add (add_le_add
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBf hGd (norm_nonneg _) hB0))
        ((norm_inner_le_norm _ _).trans
          (mul_le_mul hBd hGg (norm_nonneg _) (mul_nonneg hLB hD0)))) hRd
    _ = _ := by ring
/-- The nonlinear forcing is continuous on every compact positive-time slab. -/
theorem mild_forcing_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U)
    (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Icc a b) := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ :=
    mild_prefix_band hΩ H P hU (ha.le.trans hab) hbT
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  have hsub : Icc a b ⊆ Ioo 0 T := by
    intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hbT⟩
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : PositiveC1Slice (U t) :=
    ⟨hU.c1 t (hsub ht), hU.positive t ⟨(hsub ht).1.le, (hsub ht).2⟩⟩
  have hb (t : ℝ) (ht : t ∈ Icc a b) : InValueBand (δ / 2) (2 * M) (U t) :=
    mc_widen_band hδ hδM (hband t ⟨ha.le.trans ht.1, ht.2⟩)
  intro t ht
  let J : ℝ := supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n
  let L : ℝ := C.B0 * mcGradFactor n + C.LB * J + C.LC
  have hJ : 0 ≤ J :=
    mul_nonneg (mc_sup_nonneg (hslice t ht).1.2.2) (mc_gradFactor_nonneg n)
  have hL : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (add_nonneg (mul_nonneg C.nonneg.1 (mc_gradFactor_nonneg n))
      (mul_nonneg C.nonneg.2.2.1 hJ)) C.nonneg.2.2.2
  have hconv := (hU.c1_continuous t (hsub ht)).mono_left (nhdsWithin_mono t hsub)
  apply Metric.tendsto_nhds.mpr
  intro e he
  have hL1 : 0 < L + 1 := by linarith only [hL]
  have hevt := Metric.tendsto_nhds.mp hconv (e / (L + 1)) (div_pos he hL1)
  have hmem : ∀ᶠ s in 𝓝[Icc a b] t, s ∈ Icc a b := self_mem_nhdsWithin
  filter_upwards [hmem, hevt] with s hs hs'
  let D : ℝ := c1Norm Ω (ambient Ω (U s - U t))
  have hsmall : |D| < e / (L + 1) := by
    simpa only [D, Real.dist_eq, sub_zero] using hs'
  have hsmall' : |D| * (L + 1) < e := (lt_div_iff₀ hL1).mp hsmall
  have hdiff : ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D :=
    mc_forcing_sub_le hn hΩ H P C (hslice s hs) (hslice t ht) (hb s hs) (hb t ht)
  rw [dist_eq_norm]
  calc
    ‖nonlinearForcing H P (U s) - nonlinearForcing H P (U t)‖ ≤ L * D := hdiff
    _ ≤ L * |D| := mul_le_mul_of_nonneg_left (le_abs_self _) hL
    _ < e := by nlinarith only [hsmall', abs_nonneg D]
/-- The forcing has the integrable weighted growth required by Duhamel slicing. -/
theorem mild_prefix_forcing_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hS : 0 < S) (hST : S < T) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ t ∈ Ioc 0 S, ‖nonlinearForcing H P (U t)‖ ≤ A * t ^ (-(1 / 2 : ℝ)) + B := by
  obtain ⟨δ, M, hδ, hδM, hband⟩ := mild_prefix_band hΩ H P hU hS.le hST
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  obtain ⟨W, hW0, hW⟩ := hU.weighted S hS hST
  have hN := mc_gradFactor_nonneg n
  have hB0 : 0 ≤ C.B0 := C.nonneg.1
  refine ⟨C.B0 * mcGradFactor n * W, C.C0, by positivity, C.nonneg.2.1, ?_⟩
  intro t ht
  have htT : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_lt hST⟩
  have hf : PositiveC1Slice (U t) :=
    ⟨hU.c1 t htT, hU.positive t ⟨ht.1.le, htT.2⟩⟩
  have hfB := mc_widen_band hδ hδM (hband t ⟨ht.1.le, ht.2⟩)
  have hsqrt := Real.sqrt_pos.2 ht.1
  have hw : supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ W / Real.sqrt t :=
    (le_div_iff₀ hsqrt).mpr (by simpa only [mul_comm] using hW t ht)
  have hp : t ^ (-(1 / 2 : ℝ)) = (Real.sqrt t)⁻¹ := by
    rw [Real.rpow_neg ht.1.le, ← Real.sqrt_eq_rpow]
  calc
    ‖nonlinearForcing H P (U t)‖ ≤
        C.B0 * (supNorm Ω (dWithin Ω (ambient Ω (U t))) * mcGradFactor n) + C.C0 :=
      mc_forcing_norm_le hn hΩ H P C hf hfB
    _ ≤ C.B0 * ((W / Real.sqrt t) * mcGradFactor n) + C.C0 :=
      add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hw hN) hB0) le_rfl
    _ = _ := by
      rw [hp, div_eq_mul_inv]
      ring
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology
open scoped ContDiff
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n} {τ : ℝ}
/-- The embedding of positive times into the closed time interval. -/
 def wp_closedTime (t : ↥(Ioc (0 : ℝ) τ)) : ↥(Icc (0 : ℝ) τ) :=
  ⟨t, t.2.1.le, t.2.2⟩
/-- Package the within derivative of a C¹ slice as a bounded continuous trace. -/
 def wp_firstTrace (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C1Regular Ω (ambient Ω f)) : KDerivative Ω :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : ↥(closure Ω) => dWithin Ω (ambient Ω f) x)
    (continuousOn_iff_continuous_domRestrict.mp
      (hf.1.continuousOn_fderivWithin (uniqueDiffOn_closure hΩ) le_rfl))
    (supNorm Ω (dWithin Ω (ambient Ω f)))
    (fun x => le_csSup hf.2.2 (Set.mem_insert_of_mem 0 ⟨x, x.property, rfl⟩))
/-- The packaged first trace has the required derivative relation. -/
 lemma wp_firstTrace_has (hΩ : IsSmoothBoundedDomain Ω φ) (f : KFun Ω)
    (hf : C1Regular Ω (ambient Ω f)) :
    ∀ x : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω f) (wp_firstTrace hΩ f hf x) (closure Ω) x := by
  intro x
  change HasFDerivWithinAt (ambient Ω f) (dWithin Ω (ambient Ω f) x) (closure Ω) x
  exact (hf.1.differentiableOn_one x x.property).hasFDerivWithinAt
/-- At a fixed time evaluation is continuous as a function of the graph element. -/
 lemma wp_eval_continuous (t : ℝ) :
    Continuous (fun w : WeightedSpace Ω τ => weightedEval w t) := by
  classical
  by_cases ht : t ∈ Icc 0 τ
  · have he : (fun w : WeightedSpace Ω τ => weightedEval w t) =
        fun w => w.val.1 ⟨t, ht⟩ := funext (fun w => wp_eval w ht)
    rw [he]
    exact (BoundedContinuousFunction.lipschitz_eval_const
      (⟨t, ht⟩ : ↥(Icc (0 : ℝ) τ))).continuous.comp
      (continuous_fst.comp continuous_subtype_val)
  · have he : (fun w : WeightedSpace Ω τ => weightedEval w t) =
        fun _ => (0 : KFun Ω) := by
      funext w
      simp [weightedEval, ht]
    rw [he]
    exact continuous_const
/-- A continuous C¹ trajectory with a finite weighted bound has a graph representative. -/
 lemma wp_pack (hΩ : IsSmoothBoundedDomain Ω φ) (U : ℝ → KFun Ω)
    (hU : ContinuousOn U (Icc 0 τ))
    (hreg : C1TimeContinuous Ω (Ioc 0 τ) U) {A : ℝ} (_hA : 0 ≤ A)
    (hbound : ∀ t ∈ Ioc 0 τ,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U t))) ≤ A) :
    ∃ w : WeightedSpace Ω τ, ∀ t ∈ Icc 0 τ, weightedEval w t = U t := by
  let : CompactSpace (↥(Icc (0 : ℝ) τ)) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  let V : BoundedContinuousFunction (↥(Icc (0 : ℝ) τ)) (KFun Ω) :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun t => U t, continuousOn_iff_continuous_domRestrict.mp hU⟩
  let J : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t =>
    wp_firstTrace hΩ (U t) (hreg.1 t t.2)
  have hJ (t : ↥(Ioc (0 : ℝ) τ)) :
      ∀ x : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (U t))
        (J t x) (closure Ω) x :=
    wp_firstTrace_has hΩ (U t) (hreg.1 t t.2)
  have hJdist (s t : ↥(Ioc (0 : ℝ) τ)) :
      dist (J s) (J t) ≤ c1Norm Ω (ambient Ω (U s - U t)) := by
    rw [dist_eq_norm, wp_c1_distance hΩ (hJ s) (hJ t)]
    exact le_add_of_nonneg_left (norm_nonneg _)
  have hJc : Continuous J := by
    rw [continuous_iff_continuousAt]
    intro t
    change Tendsto J (𝓝 t) (𝓝 (J t))
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun s : ↥(Ioc (0 : ℝ) τ) =>
        c1Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) :=
      (tendsto_nhdsWithin_iff_subtype t.2 _ _).mp (hreg.2 t t.2)
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (Eventually.of_forall fun s => hJdist s t) hlim
  let G : ↥(Ioc (0 : ℝ) τ) → KDerivative Ω := fun t => Real.sqrt (t : ℝ) • J t
  have hGc : Continuous G := (Real.continuous_sqrt.comp continuous_subtype_val).smul hJc
  have hGn (t : ↥(Ioc (0 : ℝ) τ)) : ‖G t‖ ≤ A := by
    change ‖Real.sqrt (t : ℝ) • J t‖ ≤ A
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      ← wp_slice_norm hΩ (hJ t)]
    exact hbound t t.2
  let p : WeightedRaw Ω τ :=
    (V, BoundedContinuousFunction.ofNormedAddCommGroup G hGc A hGn)
  have hp : WeightedCompatible Ω τ p := by
    intro t x
    change HasFDerivWithinAt (ambient Ω (U t))
      ((Real.sqrt (t : ℝ))⁻¹ • (Real.sqrt (t : ℝ) • J t x)) (closure Ω) x
    rw [smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.2 t.2.1).ne', one_smul]
    exact hJ t x
  refine ⟨⟨p, hp⟩, ?_⟩
  intro t ht
  rw [wp_eval _ ht]
  rfl
/-- N04: the compatible derivative graph is closed in the Banach product. -/
theorem weighted_graph_closed (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    IsClosed {p : WeightedRaw Ω τ | WeightedCompatible Ω τ p} := by
  apply isSeqClosed_iff_isClosed.mp
  intro p q hp hlim
  change WeightedCompatible Ω τ q
  intro t x
  let v : ℕ → KFun Ω := fun j => (p j).1 (wp_closedTime t)
  let J : ℕ → KDerivative Ω := fun j => wp_trace (p j) t
  let V : KFun Ω := q.1 (wp_closedTime t)
  let K : KDerivative Ω := wp_trace q t
  have hder (j : ℕ) :
      ∀ y : ↥(closure Ω), HasFDerivWithinAt (ambient Ω (v j))
        (J j y) (closure Ω) y := by
    have hj : WeightedCompatible Ω τ (p j) := hp j
    exact hj t
  have hreg (j : ℕ) : C1Regular Ω (ambient Ω (v j)) :=
    wp_slice_regular hΩ (hder j)
  have hcv : Continuous (fun r : WeightedRaw Ω τ => r.1 (wp_closedTime t)) :=
    (BoundedContinuousFunction.lipschitz_eval_const (wp_closedTime t)).continuous.comp
      continuous_fst
  have hcJ : Continuous (fun r : WeightedRaw Ω τ => wp_trace r t) := by
    change Continuous (fun r : WeightedRaw Ω τ => (Real.sqrt (t : ℝ))⁻¹ • r.2 t)
    exact Continuous.const_smul (M := ℝ)
      ((BoundedContinuousFunction.lipschitz_eval_const t).continuous.comp continuous_snd) _
  have hv : Tendsto v atTop (𝓝 V) := (hcv.tendsto q).comp hlim
  have hJ : Tendsto J atTop (𝓝 K) := (hcJ.tendsto q).comp hlim
  have hC : CauchyFor (fun u z => c1Norm Ω (ambient Ω (u - z))) v := by
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv (ε / 4) (by positivity)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hJ (ε / 4) (by positivity)
    refine ⟨max N M, ?_⟩
    intro i hi j hj
    have hvi := hN i ((le_max_left N M).trans hi)
    have hvj := hN j ((le_max_left N M).trans hj)
    have hJi := hM i ((le_max_right N M).trans hi)
    have hJj := hM j ((le_max_right N M).trans hj)
    have hvij := dist_triangle (v i) V (v j)
    have hJij := dist_triangle (J i) K (J j)
    rw [dist_comm V (v j)] at hvij
    rw [dist_comm K (J j)] at hJij
    change c1Norm Ω (ambient Ω (v i - v j)) < ε
    rw [wp_c1_distance hΩ (hder i) (hder j)]
    simp only [← dist_eq_norm]
    linarith only [hvi, hvj, hJi, hJj, hvij, hJij]
  obtain ⟨g, hg, hconv⟩ := c1_complete hΩ hreg hC
  have hvg : Tendsto v atTop (𝓝 g) :=
    c1_convergence_implies_uniform hΩ hreg hg hconv
  have hgV : g = V := tendsto_nhds_unique hvg hv
  let Jg := wp_firstTrace hΩ g hg
  have hJg : ∀ y : ↥(closure Ω),
      HasFDerivWithinAt (ambient Ω g) (Jg y) (closure Ω) y :=
    wp_firstTrace_has hΩ g hg
  have hlimJ : Tendsto J atTop (𝓝 Jg) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hconv ε hε
    refine ⟨N, ?_⟩
    intro j hj
    have hh := hN j hj
    change c1Norm Ω (ambient Ω (v j - g)) < ε at hh
    rw [wp_c1_distance hΩ (hder j) hJg] at hh
    rw [dist_eq_norm]
    linarith only [hh, norm_nonneg (v j - g)]
  have hJK : Jg = K := tendsto_nhds_unique hlimJ hJ
  change HasFDerivWithinAt (ambient Ω V) (K x) (closure Ω) x
  rw [← hgV, ← hJK]
  exact hJg x
/-- N04: completeness is a theorem about the inherited metric, not a fabricated norm. -/
theorem weighted_complete (hΩ : IsSmoothBoundedDomain Ω φ) (τ : ℝ) :
    CompleteSpace (WeightedSpace Ω τ) := by
  exact (weighted_graph_closed hΩ τ).isComplete.completeSpace_coe
/-- Heat orbits have actual representatives in the complete weighted space. -/
theorem exists_heat_center (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ)
    (_hτ : 0 < τ) (hτ1 : τ ≤ 1) (f : KFun Ω) :
    ∃ c : WeightedSpace Ω τ, IsHeatCenter H f c := by
  have hU : ContinuousOn (fun t => H.op t f) (Icc 0 τ) :=
    (H.spec.continuous f).mono (fun _ ht => ht.1)
  have hsub : Ioc (0 : ℝ) τ ⊆ Ioi 0 := fun _ ht => ht.1
  have hreg : C1TimeContinuous Ω (Ioc 0 τ) (fun t => H.op t f) := by
    refine ⟨fun t ht => (c2_controls_c1 hΩ ((H.spec.classical f).1 t ht.1)).1, ?_⟩
    intro t ht
    have hlim := ((H.spec.classical f).2 t ht.1).mono_left (nhdsWithin_mono t hsub)
    have hdiff (s : ℝ) (hs : s ∈ Ioc 0 τ) :
        C2Regular Ω (ambient Ω (H.op s f - H.op t f)) := by
      apply c2Regular_of_contDiffOn hΩ
      rw [wp_ambient_sub]
      exact ((H.spec.classical f).1 s hs.1).1.sub ((H.spec.classical f).1 t ht.1).1
    apply squeeze_zero' ?_ ?_ hlim
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hr := (c2_controls_c1 hΩ (hdiff s hs)).1
      exact (le_csSup hr.2.1 (Set.mem_insert 0 _)).trans (c1_controls_values hr)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (c2_controls_c1 hΩ (hdiff s hs)).2
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  apply wp_pack hΩ (fun t => H.op t f) hU hreg (A := CH * ‖f‖)
    (mul_nonneg hCH.1 (norm_nonneg _))
  intro t ht
  calc
    _ ≤ Real.sqrt t * (CH * t ^ (-(1 / 2 : ℝ)) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (hCH.2 t ⟨ht.1, ht.2.trans hτ1⟩ f)
        (Real.sqrt_nonneg _)
    _ = CH * (Real.sqrt t * t ^ (-(1 / 2 : ℝ))) * ‖f‖ := by ring
    _ = CH * ‖f‖ := by rw [wp_sqrt_rpow ht.1, mul_one]
/-- N05: the positive ball is closed in the weighted space. -/
theorem positive_ball_closed (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    IsClosed (positiveBall c f δ) := by
  change IsClosed ({w : WeightedSpace Ω τ | weightedEval w 0 = f} ∩
    {w : WeightedSpace Ω τ | dist w c ≤ δ / 2})
  exact (isClosed_eq (wp_eval_continuous 0) continuous_const).inter
    (isClosed_le (continuous_id.dist continuous_const) continuous_const)
/-- N05: the positive ball is complete in the inherited metric. -/
theorem positive_ball_complete (hΩ : IsSmoothBoundedDomain Ω φ)
    (c : WeightedSpace Ω τ) (f : KFun Ω) (δ : ℝ) :
    CompleteSpace (PositiveBall c f δ) := by
  let : CompleteSpace (WeightedSpace Ω τ) := weighted_complete hΩ τ
  exact (positive_ball_closed c f δ).isComplete.completeSpace_coe
/-- N05: the heat center belongs to the ball, so it is nonempty. -/
theorem positive_ball_nonempty (H : NeumannHeat Ω φ)
    {f : KFun Ω} {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (hτ : 0 < τ) {δ : ℝ} (hδ : 0 < δ) :
    Nonempty (PositiveBall c f δ) := by
  refine ⟨⟨c, ?_⟩⟩
  change weightedEval c 0 = f ∧ dist c c ≤ δ / 2
  refine ⟨?_, ?_⟩
  · rw [hc 0 ⟨le_rfl, hτ.le⟩, H.spec.zero]
    rfl
  · rw [dist_self]
    exact (half_pos hδ).le
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
/-- Multiplication by a nonnegative coefficient consumes at most the prescribed budget. -/
 lemma pc_small_product {a r k x : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hk : 0 < k) (hx : x ≤ r / (k * (a + 1))) : a * x ≤ r / k := by
  have ha1 : 0 < a + 1 := by linarith
  have hd : 0 < k * (a + 1) := mul_pos hk ha1
  calc
    _ ≤ a * (r / (k * (a + 1))) := mul_le_mul_of_nonneg_left hx ha
    _ ≤ (a + 1) * (r / (k * (a + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hr hd.le)
    _ = r / k := by
      field_simp
/-- N07: the explicit time satisfies both smallness inequalities. -/
theorem chosenLocalTime_spec {CH : ℝ} (hCH : 0 ≤ CH)
    (hδ : 0 < δ) (hδM : δ ≤ M) (C : CoefficientBounds H P δ M) :
    0 < chosenLocalTime CH C ∧ chosenLocalTime CH C ≤ 1 ∧
      selfMapSize CH C (chosenLocalTime CH C) ≤ δ / 2 ∧
      contractionSize CH C (chosenLocalTime CH C) ≤ 1 / 2 := by
  obtain ⟨hB, hC, hLB, hLC⟩ := C.nonneg
  have hM : 0 ≤ M := hδ.le.trans hδM
  let r : ℝ := δ / 2
  let A := (2 + Real.pi * CH) * C.B0 * (CH * M + r)
  let D := (1 + 2 * CH) * C.C0
  let E₀ := (2 + Real.pi * CH) * (C.B0 + C.LB * (CH * M + r))
  let F := (1 + 2 * CH) * C.LC
  have hr : 0 < r := by dsimp [r]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hE : 0 ≤ E₀ := by dsimp [E₀]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let a := r / (2 * (A + 1))
  let d := r / (2 * (D + 1))
  let e := 1 / (4 * (E₀ + 1))
  let g := 1 / (4 * (F + 1))
  have ha : 0 < a := by dsimp [a]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have he : 0 < e := by dsimp [e]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  let T := min 1 (min (a ^ 2) (min d (min (e ^ 2) g)))
  have hT : 0 < T := by
    dsimp only [T]
    exact lt_min zero_lt_one (lt_min (by positivity : 0 < a ^ 2)
      (lt_min hd (lt_min (by positivity : 0 < e ^ 2) hg)))
  have hT1 : T ≤ 1 := min_le_left _ _
  have hTa : T ≤ a ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hTd : T ≤ d :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTe : T ≤ e ^ 2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  have hTg : T ≤ g :=
    (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have hsa : Real.sqrt T ≤ a := by
    calc
      _ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hTa
      _ = a := Real.sqrt_sq ha.le
  have hse : Real.sqrt T ≤ e := by
    calc
      _ ≤ Real.sqrt (e ^ 2) := Real.sqrt_le_sqrt hTe
      _ = e := Real.sqrt_sq he.le
  have hA' : A * Real.sqrt T ≤ r / 2 :=
    pc_small_product hA hr.le (by norm_num) hsa
  have hD' : D * T ≤ r / 2 :=
    pc_small_product hD hr.le (by norm_num) hTd
  have hE' : E₀ * Real.sqrt T ≤ 1 / 4 :=
    pc_small_product hE (by norm_num) (by norm_num) hse
  have hF' : F * T ≤ 1 / 4 :=
    pc_small_product hF (by norm_num) (by norm_num) hTg
  change 0 < T ∧ T ≤ 1 ∧ A * Real.sqrt T + D * T ≤ r ∧
    E₀ * Real.sqrt T + F * T ≤ 1 / 2
  exact ⟨hT, hT1, by linarith only [hA', hD'], by linarith only [hE', hF']⟩
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory
open scoped ContDiff NNReal
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
variable {τ δ M : ℝ} {H : NeumannHeat Ω φ} {P : Parameters}
open InnerProductSpace
open scoped BigOperators
/-- N07: the quantitative difference estimate in the actual weighted metric. -/
theorem picard_difference_bound (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c)
    (w z : PositiveBall c f δ) :
    dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
      (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) ≤
        contractionSize CH C τ * dist w z := by
  obtain ⟨hB, hC, hLB, hLC⟩ := C.nonneg
  have hCH0 := hCH.1
  have hM : 0 ≤ M := hδ.le.trans hδM
  let J := CH * M + δ / 2
  let A := C.B0 + C.LB * J
  let D := dist w z
  let Fw : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval w.val t)
  let Fz : ℝ → KFun Ω := fun t => nonlinearForcing H P (weightedEval z.val t)
  let F : ℝ → KFun Ω := fun t => Fw t - Fz t
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := dist_nonneg
  have hAw : 0 ≤ C.B0 * J := mul_nonneg hB hJ
  obtain ⟨hwc, hwF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w
  obtain ⟨hzc, hzF⟩ := pc_forcing_data hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc z
  have hFc : ContinuousOn F (Ioc 0 τ) := hwc.sub hzc
  obtain ⟨hwb, _⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  obtain ⟨hzb, hzg⟩ := positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc z
  have hwreg := (weighted_regular hΩ w.val).2.1
  have hzreg := (weighted_regular hΩ z.val).2.1
  obtain ⟨hval, hgrad⟩ := weighted_distance_estimates hΩ w.val z.val
  have hδ2 : 0 < δ / 2 := by linarith
  have hF : ∀ t ∈ Ioc 0 τ, ‖F t‖ ≤ (A * D) * t ^ (-(1 / 2 : ℝ)) + C.LC * D := by
    intro t ht
    have ht' : t ∈ Icc 0 τ := ⟨ht.1.le, ht.2⟩
    let u := weightedEval w.val t
    let v := weightedEval z.val t
    have hu : PositiveC1Slice u :=
      ⟨hwreg t ht, fun x => hδ2.trans_le (hwb t ht' x).1⟩
    have hv : PositiveC1Slice v :=
      ⟨hzreg t ht, fun x => hδ2.trans_le (hzb t ht' x).1⟩
    have hvd : ‖u - v‖ ≤ D := hval t ht'
    have hgd : supNorm Ω (dWithin Ω (ambient Ω (u - v))) ≤
        D * t ^ (-(1 / 2 : ℝ)) := _root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_8ec3f30ef1 ht.1 (hgrad t ht)
    have hgv : supNorm Ω (dWithin Ω (ambient Ω v)) ≤
        J * t ^ (-(1 / 2 : ℝ)) := _root_.Chemotaxis.HigherDim.Existence.pc_unweight_from_8ec3f30ef1 ht.1 (hzg t ht)
    have hgv0 := _root_.Chemotaxis.HigherDim.Existence.pc_sup_nonneg_from_8ec3f30ef1 hv.1.2.2
    change ‖nonlinearForcing H P u - nonlinearForcing H P v‖ ≤ _
    calc
      _ ≤ C.B0 * supNorm Ω (dWithin Ω (ambient Ω (u - v))) +
          (C.LB * ‖u - v‖) * supNorm Ω (dWithin Ω (ambient Ω v)) +
          C.LC * ‖u - v‖ :=
        pc_forcing_sub_bound hn hΩ H P C hu hv (hwb t ht') (hzb t ht')
      _ ≤ C.B0 * (D * t ^ (-(1 / 2 : ℝ))) +
          (C.LB * D) * (J * t ^ (-(1 / 2 : ℝ))) + C.LC * D :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left hgd hB)
          (mul_le_mul (mul_le_mul_of_nonneg_left hvd hLB) hgv hgv0 (mul_nonneg hLB hD)))
          (mul_le_mul_of_nonneg_left hvd hLC)
      _ = _ := by dsimp only [A]; ring
  have hiw := (duhamel_weighted_regular hn hΩ H hτ hτ1 hAw hC hwc hwF).1
  have hiz := (duhamel_weighted_regular hn hΩ H hτ hτ1 hAw hC hzc hzF).1
  have he : ∀ t ∈ Icc 0 τ,
      weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w) t -
        weightedEval (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) t =
          duhamelFrom H 0 F t := by
    intro t ht
    rw [picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t ht,
      picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc z t ht]
    change H.op t f + duhamelFrom H 0 Fw t -
      (H.op t f + duhamelFrom H 0 Fz t) = _
    calc
      _ = duhamelFrom H 0 Fw t - duhamelFrom H 0 Fz t := by abel
      _ = duhamelFrom H 0 F t := by
        rcases eq_or_lt_of_le ht.1 with hz | hp
        · subst t
          simp [duhamelFrom]
        · have ht' : t ∈ Ioc 0 τ := ⟨hp, ht.2⟩
          unfold duhamelFrom
          rw [← integral_sub (hiw t ht') (hiz t ht')]
          apply setIntegral_congr_fun measurableSet_Ioo
          intro s _
          change H.op (t - s) (Fw s) - H.op (t - s) (Fz s) =
            H.op (t - s) (Fw s - Fz s)
          rw [map_sub]
  calc
    _ ≤ (2 + Real.pi * CH) * (A * D) * Real.sqrt τ +
        (1 + 2 * CH) * (C.LC * D) * τ :=
      pc_duhamel_distance hn hΩ H hτ hτ1 hCH (mul_nonneg hA hD)
        (mul_nonneg hLC hD) hFc hF _ _ he
    _ = _ := by
      unfold contractionSize
      dsimp only [A, J, D]
      ring
/-- N07: the numerical smallness condition gives a Mathlib contraction. -/
theorem picard_contracting (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    {CH : ℝ} (hCH : HeatGradientBound H CH)
    (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ContractingWith (1 / 2 : ℝ≥0)
      (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
  intro w z
  change dist (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w)
    (picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc z) ≤
      ((1 / 2 : ℝ≥0) : ℝ) * dist w z
  have h := picard_difference_bound hn hΩ H P hτ hτ1 hδ hδM hCH C hf hc w z
  have hd : 0 ≤ dist w z := dist_nonneg
  have h' := h.trans (mul_le_mul_of_nonneg_right hcontract hd)
  norm_num at ⊢
  exact h'
end
end Chemotaxis.HigherDim.Existence
end

section
open Set Filter Topology MeasureTheory Laplacian
open scoped ContDiff BigOperators
namespace Chemotaxis.HigherDim.Existence
noncomputable section
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- N08: Banach's theorem gives a fixed point in the concrete complete ball. -/
theorem picard_fixed_point (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {τ δ M CH : ℝ}
    (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδM : δ ≤ M)
    (hCH : HeatGradientBound H CH) (C : CoefficientBounds H P δ M)
    (hsmall : selfMapSize CH C τ ≤ δ / 2)
    (hcontract : contractionSize CH C τ ≤ 1 / 2)
    {f : KFun Ω} (hf : InValueBand δ M f)
    {c : WeightedSpace Ω τ} (hc : IsHeatCenter H f c) :
    ∃ w : PositiveBall c f δ,
      Function.IsFixedPt
        (picardMap hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hf hc) w := by
  let : CompleteSpace (PositiveBall c f δ) := positive_ball_complete hΩ c f δ
  let : Nonempty (PositiveBall c f δ) := positive_ball_nonempty H hc hτ hδ
  have h := picard_contracting hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hcontract hf hc
  exact ⟨ContractingWith.fixedPoint _ h, h.fixedPoint_isFixedPt⟩
/-- N08: a common positive lifespan exists for every profile in the same value band. -/
theorem exists_positive_mild (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, InValueBand δ M f →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U ∧
          ∀ t ∈ Ico 0 τ, InValueBand (δ / 2) (2 * M) (U t) := by
  obtain ⟨CH, hCH⟩ := exists_heat_gradient_constant hn hΩ H
  obtain ⟨C⟩ := exists_coefficient_bounds hn hΩ H P hδ hδM
  let τ : ℝ := chosenLocalTime CH C
  have htime : 0 < τ ∧ τ ≤ 1 ∧ selfMapSize CH C τ ≤ δ / 2 ∧
      contractionSize CH C τ ≤ 1 / 2 := chosenLocalTime_spec hCH.1 hδ hδM C
  obtain ⟨hτ, hτ1, hsmall, hcontract⟩ := htime
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro f hf
  obtain ⟨c, hc⟩ := exists_heat_center hn hΩ H hτ hτ1 f
  obtain ⟨w, hw⟩ :=
    picard_fixed_point hn hΩ H P hτ hτ1 hδ hδM hCH C hsmall hcontract hf hc
  have hfix : picardLift hn hΩ H P hτ hτ1 hδ hδM hf hc w = w.val :=
    congrArg Subtype.val hw.eq
  obtain ⟨hcont, hreg⟩ := weighted_regular hΩ w.val
  obtain ⟨hband, hgrad⟩ :=
    positive_ball_bounds hΩ H hCH hδ hδM hτ hτ1 hf hc w
  have hs : Ico (0 : ℝ) τ ⊆ Icc 0 τ :=
    fun _ ht => ⟨ht.1, ht.2.le⟩
  have hs' : Ioo (0 : ℝ) τ ⊆ Ioc 0 τ :=
    fun _ ht => ⟨ht.1, ht.2.le⟩
  refine ⟨weightedEval w.val, ?_, fun t ht => hband t (hs ht)⟩
  refine
    { initial := w.property.1
      continuous := hcont.mono hs
      positive := ?_
      c1 := fun t ht => hreg.1 t (hs' ht)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht x
    exact (half_pos hδ).trans_le (hband t (hs ht) x).1
  · intro t ht
    exact (hreg.2 t (hs' ht)).mono_left (nhdsWithin_mono t hs')
  · intro S hS hSτ
    exact ⟨CH * M + δ / 2,
      add_nonneg (mul_nonneg hCH.1 (hδ.le.trans hδM)) (half_pos hδ).le,
      fun t ht => hgrad t ⟨ht.1, ht.2.trans hSτ.le⟩⟩
  · intro t ht
    have he := picardLift_values hn hΩ H P hτ hτ1 hδ hδM hf hc w t (hs ht)
    rw [hfix] at he
    exact he
/-- The forcing is continuous on a positive prefix, including its right endpoint. -/
 theorem ms_forcing_prefix_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have ht0 : 0 < t := ht.1
  have htb : t ≤ b := ht.2
  have hhalf : 0 < t / 2 := by linarith
  have hhalf' : t / 2 < t := by linarith
  refine ⟨Ioi (t / 2), isOpen_Ioi, hhalf', ?_⟩
  apply (mild_forcing_continuous hn hΩ H P hU hhalf (by linarith) hbT).mono
  intro s hs
  exact ⟨hs.2.le, hs.1.2⟩
/-- Each finite value supremum is nonnegative. -/
 lemma ms_half_sup_nonneg {Y : Type*} [NormedAddCommGroup Y] {g : E n → Y}
    (hg : ValuesBounded Ω g) : 0 ≤ supNorm Ω g :=
  le_csSup hg (Set.mem_insert 0 _)
/-- On a neighborhood of any positive interior time the restarted Duhamel
evolution supplies all the density traces and the actual time derivative. -/
 theorem ms_density_local (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) {t : ℝ} (ht : t ∈ Ioo 0 T) :
    C2Regular Ω (ambient Ω (U t)) ∧
      Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) ∧
      DifferentiableAt ℝ U t ∧ ContinuousAt (deriv U) t ∧
      NeumannBC Ω φ (ambient Ω (U t)) ∧
      ∀ x ∈ closure Ω, ambient Ω (deriv U t) x =
        lapWithin Ω (ambient Ω (U t)) x + rawNonlinearForcing H P (U t) x := by
  let a : ℝ := t / 3
  let a' : ℝ := 2 * t / 3
  let b : ℝ := (t + T) / 2
  have ha : 0 < a := by dsimp only [a]; linarith only [ht.1]
  have haa' : a < a' := by dsimp only [a, a']; linarith only [ht.1]
  have ha't : a' < t := by dsimp only [a']; linarith only [ht.1]
  have htb : t < b := by dsimp only [b]; linarith only [ht.2]
  have hbT : b < T := by dsimp only [b]; linarith only [ht.2]
  have hab : a < b := haa'.trans (ha't.trans htb)
  have hb : 0 < b := ha.trans hab
  let F : ℝ → KFun Ω := fun s => nonlinearForcing H P (U s)
  have hFc := ms_forcing_prefix_continuous hn hΩ H P hU hbT
  obtain ⟨A, B, hA, hB, hbound⟩ := mild_prefix_forcing_bound hn hΩ H P hU hb hbT
  have hFc' : ContinuousOn F (Icc a b) :=
    mild_forcing_continuous hn hΩ H P hU ha hab.le hbT
  have hFθ : HolderTimeContinuous Ω (1 / 4) (Icc a b) F :=
    (mild_forcing_holder hn hΩ H P hU ha hab hbT).1
  let V := evolutionFrom H a (U a) F
  let D := evolutionDerivative H a (U a) F
  have hup := evolution_classical_upgrade hn hΩ H haa' (ha't.trans htb)
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (U a) F hFc' hFθ
  have heq := evolution_classical_equation hn hΩ H hab
    (θ := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (U a) F hFc' hFθ
  have hV (s : ℝ) (hs : s ∈ Ioo a b) : U s = V s := by
    have hsT : s ∈ Ico 0 T := ⟨ha.le.trans hs.1.le, hs.2.trans hbT⟩
    have haT : a ∈ Ico 0 T := ⟨ha.le, hab.trans hbT⟩
    have hsEq : U s = evolutionFrom H 0 f F s := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild s hsT
    have haEq : U a = evolutionFrom H 0 f F a := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a haT
    change U s = H.op (s - a) (U a) + duhamelFrom H a F s
    rw [hsEq, evolution_restart H hb hA hB hFc hbound ha.le hs.1 hs.2.le, ← haEq]
  have hD (s : ℝ) (hs : s ∈ Ioo a b) : HasDerivAt U (D s) s := by
    apply (heq s hs).1.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with r hr
    exact hV r hr
  have htV : t ∈ Ioo a b := ⟨haa'.trans ha't, htb⟩
  have ht' : t ∈ Icc a' b := ⟨ha't.le, htb.le⟩
  have htV' := hV t htV
  have hreg : C2Regular Ω (ambient Ω (U t)) := by
    rw [htV']
    exact hup.2.1.1 t ht'
  have hlim : Tendsto (fun s => c2Norm Ω (ambient Ω (V s - V t)))
      (𝓝[Icc a' b] t) (𝓝 0) := hup.2.1.2 t ht'
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds ha't htb)] at hlim
  have hlim' : Tendsto (fun s => c2Norm Ω (ambient Ω (U s - U t))) (𝓝 t) (𝓝 0) := by
    refine hlim.congr' ?_
    filter_upwards [Ioo_mem_nhds htV.1 htV.2] with s hs
    rw [hV s hs, htV']
  have hDc : ContinuousAt D t :=
    (hup.2.2.1 t ⟨htV.1, htb.le⟩).continuousAt (Ioc_mem_nhds htV.1 htb)
  have hUc : ContinuousAt (deriv U) t := by
    apply hDc.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds htV.1 htV.2] with s hs
    exact (hD s hs).deriv
  have hbc : NeumannBC Ω φ (ambient Ω (U t)) := by
    rw [htV']
    exact hup.2.2.2 t ht'
  refine ⟨hreg, hlim', (hD t htV).differentiableAt, hUc, hbc, ?_⟩
  intro x hx
  have hs : PositiveC1Slice (U t) :=
    ⟨hU.c1 t ht, hU.positive t ⟨ht.1.le, ht.2⟩⟩
  have h := (heq t htV).2 x hx
  change ambient Ω (D t) x = heatLaplacian Ω (ambient Ω (V t)) x +
    ambient Ω (F t) x at h
  rw [← htV', ambient_apply (F t) hx] at h
  change ambient Ω (D t) x = lapWithin Ω (ambient Ω (U t)) x +
    nonlinearForcing H P (U t) ⟨x, hx⟩ at h
  rw [nonlinearForcing_apply hn hΩ H P hs ⟨x, hx⟩] at h
  rw [(hD t htV).deriv]
  exact h
/-- N09c: the second Duhamel pass gives classicality, including the boundary traces. -/
theorem mild_classical (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) :
    MildClassicalRegularity H P T U := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) := ms_density_local hn hΩ H P hU ht
  have hv (t : ℝ) (ht : t ∈ Ioo 0 T) :
      C2Regular Ω (ambient Ω (signalValue H P (U t))) ∧
      Tendsto (fun s => c2Norm Ω (ambient Ω
        (signalValue H P (U s) - signalValue H P (U t)))) (𝓝 t) (𝓝 0) ∧
      IsSignal Ω φ P (ambient Ω (U t)) (ambient Ω (signalValue H P (U t))) := by
    let a : ℝ := t / 2
    let b : ℝ := (t + T) / 2
    have ha : 0 < a := by dsimp only [a]; linarith only [ht.1]
    have hat : a < t := by dsimp only [a]; linarith only [ht.1]
    have htb : t < b := by dsimp only [b]; linarith only [ht.2]
    have hbT : b < T := by dsimp only [b]; linarith only [ht.2]
    obtain ⟨hreg, hsig⟩ := ms_signal_slab hn hΩ H P hU ha (hat.trans htb) hbT
    have ht' : t ∈ Icc a b := ⟨hat.le, htb.le⟩
    refine ⟨hreg.1 t ht', ?_, hsig t ht'⟩
    have hlim := hreg.2 t ht'
    rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hat htb)] at hlim
    exact hlim
  exact
    { spatial := ⟨fun t ht => (hd t ht).1,
        fun t ht => (hd t ht).2.1.mono_left nhdsWithin_le_nhds⟩
      differentiable := fun t ht => (hd t ht).2.2.1
      derivative_continuous := fun t ht => (hd t ht).2.2.2.1.continuousWithinAt
      neumann := fun t ht => (hd t ht).2.2.2.2.1
      signal_spatial := ⟨fun t ht => (hv t ht).1,
        fun t ht => (hv t ht).2.1.mono_left nhdsWithin_le_nhds⟩
      signal := fun t ht => (hv t ht).2.2
      equation := fun t ht => (hd t ht).2.2.2.2.2 }
/-- Joint continuity of evaluation on the closure follows from continuity of
the bounded-continuous-function-valued path. -/
 theorem ms_ambient_joint_continuous {I : Set ℝ} {V : ℝ → KFun Ω}
    (hV : ContinuousOn V I) :
    ContinuousOn (fun q : ℝ × E n => ambient Ω (V q.1) q.2)
      (I ×ˢ closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let X := ↥(I ×ˢ closure Ω)
  have ht : Continuous (fun q : X => (⟨q.val.1, q.property.1⟩ : ↥I)) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hx : Continuous (fun q : X => (⟨q.val.2, q.property.2⟩ : ↥(closure Ω))) :=
    (continuous_snd.comp continuous_subtype_val).subtype_mk _
  have htime : Continuous (fun q : X => V q.val.1) := hV.domRestrict.comp ht
  change Continuous (fun q : X => ambient Ω (V q.val.1) q.val.2)
  have he : (fun q : X => ambient Ω (V q.val.1) q.val.2) =
      (fun q : X => V q.val.1 ⟨q.val.2, q.property.2⟩) :=
    funext fun q => ambient_apply (V q.val.1) q.property.2
  rw [he]
  exact htime.eval hx
/-- Bounded linear evaluation carries the value-space derivative to the
scalar time derivative at any fixed point of the closure. -/
 theorem ms_ambient_hasDerivAt {U : ℝ → KFun Ω} {t : ℝ}
    (hU : DifferentiableAt ℝ U t) {x : E n} (hx : x ∈ closure Ω) :
    HasDerivAt (fun s => ambient Ω (U s) x) (ambient Ω (deriv U t) x) t := by
  let L : KFun Ω →L[ℝ] ℝ :=
    BoundedContinuousFunction.evalCLM ℝ (⟨x, hx⟩ : ↥(closure Ω))
  have h : HasDerivAt (fun s => L (U s)) (L (deriv U t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hU.hasDerivAt
  have he (s : ℝ) : ambient Ω (U s) x = L (U s) := ambient_apply (U s) hx
  rw [funext he, ambient_apply (deriv U t) hx]
  exact h
/-- N10: forget the mild structure and recover the supplied ambient classical predicate. -/
theorem mild_to_isSolution (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (_hT : 0 < T) (hU : IsMildSolution H P T f U) :
    IsSolution Ω φ P T (ambient Ω f)
      (fun t => ambient Ω (U t))
      (fun t => ambient Ω (signalValue H P (U t))) := by
  have h := mild_classical hn hΩ H P hU
  refine
    { continuousOn := ms_ambient_joint_continuous hU.continuous
      initial := ?_
      pos := ?_
      contDiffOn := fun t ht => (h.spatial.1 t ht).1
      differentiableAt := ?_
      continuousOn_deriv := ?_
      neumann := h.neumann
      signal := h.signal
      equation := ?_ }
  · intro x hx
    rw [hU.initial]
  · intro t ht x hx
    rw [ambient_apply (U t) hx]
    exact hU.positive t ht ⟨x, hx⟩
  · intro t ht x hx
    exact (ms_ambient_hasDerivAt (h.differentiable t ht) hx).differentiableAt
  · apply (ms_ambient_joint_continuous h.derivative_continuous).congr
    intro q hq
    exact (ms_ambient_hasDerivAt (h.differentiable q.1 hq.1) hq.2).deriv
  · intro t ht x hx
    rw [(ms_ambient_hasDerivAt (h.differentiable t ht) (subset_closure hx)).deriv,
      h.equation t ht x (subset_closure hx),
      lapWithin_eq_laplacian hΩ (h.spatial.1 t ht) hx]
    have hpos : PositiveC1Slice (U t) :=
      ⟨hU.c1 t ht, hU.positive t ⟨ht.1.le, ht.2⟩⟩
    have hf := nonlinear_flux_expansion hn hΩ H P hpos (h.signal t ht) hx
    linarith only [hf]
/-- Translating a mild trajectory to a nonnegative starting time preserves the
mild class. The shifted square-root weight is bounded by the original one. -/
 theorem ms_shift_mild (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T a : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (ha : 0 ≤ a) (haT : a < T) :
    IsMildSolution H P (T - a) (U a) (fun s => U (s + a)) := by
  have hmap0 : MapsTo (fun s : ℝ => s + a) (Ico 0 (T - a)) (Ico 0 T) := by
    intro s hs
    exact ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
  have hmap : MapsTo (fun s : ℝ => s + a) (Ioo 0 (T - a)) (Ioo 0 T) := by
    intro s hs
    exact ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
  have hcont : Continuous (fun s : ℝ => s + a) := continuous_id.add continuous_const
  refine
    { initial := by simp
      continuous := hU.continuous.comp' hcont.continuousOn hmap0
      positive := fun s hs => hU.positive (s + a) (hmap0 hs)
      c1 := fun s hs => hU.c1 (s + a) (hmap hs)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro s hs
    have hm : Tendsto (fun r : ℝ => r + a) (𝓝[Ioo 0 (T - a)] s)
        (𝓝[Ioo 0 T] (s + a)) :=
      hcont.continuousWithinAt.tendsto_nhdsWithin hmap
    exact (hU.c1_continuous (s + a) (hmap hs)).comp hm
  · intro b hb hbT
    have hab : 0 < b + a := by linarith only [hb, ha]
    have habT : b + a < T := by linarith only [hbT]
    obtain ⟨A, hA, hgrad⟩ := hU.weighted (b + a) hab habT
    refine ⟨A, hA, ?_⟩
    intro s hs
    have hsa : s + a ∈ Ioc 0 (b + a) :=
      ⟨by linarith only [hs.1, ha], by linarith only [hs.2]⟩
    have hsT : s + a ∈ Ioo 0 T := ⟨hsa.1, hsa.2.trans_lt habT⟩
    have hd := ms_half_sup_nonneg (hU.c1 (s + a) hsT).2.2
    have hle : s ≤ s + a := by linarith only [ha]
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hd).trans
      (hgrad (s + a) hsa)
  · intro s hs
    change U (s + a) = H.op s (U a) +
      ∫ r in Ioo 0 s, H.op (s - r) (nonlinearForcing H P (U (r + a)))
    rcases eq_or_lt_of_le hs.1 with hz | hp
    · subst s
      simp [H.spec.zero]
    · have hsT := hmap0 hs
      have hpos : 0 < s + a := by linarith only [hp, ha]
      let F : ℝ → KFun Ω := fun r => nonlinearForcing H P (U r)
      have hFc : ContinuousOn F (Ioc 0 (s + a)) :=
        ms_forcing_prefix_continuous hn hΩ H P hU hsT.2
      obtain ⟨A, B, hA, hB, hF⟩ :=
        mild_prefix_forcing_bound hn hΩ H P hU hpos hsT.2
      have hsEq : U (s + a) = evolutionFrom H 0 f F (s + a) := by
        simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild (s + a) hsT
      have haEq : U a = evolutionFrom H 0 f F a := by
        simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild a ⟨ha, haT⟩
      have hrestart := evolution_restart (a := a) (t := s + a) H hpos hA hB
        hFc hF ha (by linarith only [hp]) le_rfl f
      rw [← hsEq, ← haEq] at hrestart
      have hd : duhamelFrom H a F (s + a) =
          ∫ r in Ioo 0 s, H.op (s - r) (F (r + a)) := by
        let G : ℝ → KFun Ω := fun r => H.op (s + a - r) (F r)
        have htrans : (∫ r in (0 : ℝ)..s, G (r + a)) =
            ∫ r in a..(s + a), G r := by
          simpa only [zero_add] using
            (intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := s) G a)
        have hle : a ≤ s + a := by linarith only [hp]
        have htrans' : (∫ r in Ioo 0 s, G (r + a)) =
            ∫ r in Ioo a (s + a), G r := by
          simpa only [intervalIntegral.integral_of_le hp.le,
            intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] using htrans
        unfold duhamelFrom
        change (∫ r in Ioo a (s + a), G r) = _
        rw [← htrans']
        apply setIntegral_congr_fun measurableSet_Ioo
        intro r _
        change H.op (s + a - (r + a)) (F (r + a)) = H.op (s - r) (F (r + a))
        have he : s + a - (r + a) = s - r := by ring
        rw [he]
      have he : s + a - a = s := by ring
      rw [he, hd] at hrestart
      exact hrestart
/-- N11: constructed positive mild solutions agree on every common time. -/
theorem mild_unique (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U W : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U) (hW : IsMildSolution H P S f W) :
    ∀ t ∈ Ico 0 (min T S), U t = W t := by
  intro t ht
  have htT : t < T := ht.2.trans_le (min_le_left _ _)
  have htS : t < S := ht.2.trans_le (min_le_right _ _)
  let I := ↥(Icc (0 : ℝ) t)
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let Eeq : Set I := {s | U (s : ℝ) = W (s : ℝ)}
  have hsubT : Icc (0 : ℝ) t ⊆ Ico 0 T :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htT⟩
  have hsubS : Icc (0 : ℝ) t ⊆ Ico 0 S :=
    fun _ hs => ⟨hs.1, hs.2.trans_lt htS⟩
  have hcU : Continuous (fun s : I => U (s : ℝ)) :=
    (hU.continuous.mono hsubT).domRestrict
  have hcW : Continuous (fun s : I => W (s : ℝ)) :=
    (hW.continuous.mono hsubS).domRestrict
  have hclosed : IsClosed Eeq := isClosed_eq hcU hcW
  have hcompact : IsCompact Eeq := hclosed.isCompact
  have hnonempty : Eeq.Nonempty := by
    refine ⟨⟨0, ⟨le_rfl, ht.1⟩⟩, ?_⟩
    change U 0 = W 0
    calc
      U 0 = H.op 0 f := by simpa using hU.mild 0 ⟨le_rfl, hT⟩
      _ = W 0 := by simpa using (hW.mild 0 ⟨le_rfl, hS⟩).symm
  obtain ⟨a, ha, hmax⟩ := hcompact.exists_isMaxOn hnonempty
    (continuous_subtype_val.continuousOn : ContinuousOn (fun s : I => (s : ℝ)) Eeq)
  have ha0 : 0 ≤ (a : ℝ) := a.property.1
  have hat : (a : ℝ) ≤ t := a.property.2
  change U (a : ℝ) = W (a : ℝ) at ha
  by_cases he : (a : ℝ) = t
  · simpa only [he] using ha
  · have hat' : (a : ℝ) < t := lt_of_le_of_ne hat he
    have haT : (a : ℝ) < T := hat'.trans htT
    have haS : (a : ℝ) < S := hat'.trans htS
    have hUs := ms_shift_mild hn hΩ H P hU ha0 haT
    have hWs : IsMildSolution H P (S - (a : ℝ)) (U a)
        (fun s => W (s + (a : ℝ))) := by
      rw [ha]
      exact ms_shift_mild hn hΩ H P hW ha0 haS
    let c := min (T - (a : ℝ)) (S - (a : ℝ))
    have hc : 0 < c := lt_min (sub_pos.mpr haT) (sub_pos.mpr haS)
    let b := min 1 (c / 2)
    have hb : 0 < b := lt_min zero_lt_one (half_pos hc)
    have hb1 : b ≤ 1 := min_le_left _ _
    have hbc : b < c := (min_le_right _ _).trans_lt (by linarith only [hc])
    have hbT : b < T - (a : ℝ) := hbc.trans_le (min_le_left _ _)
    have hbS : b < S - (a : ℝ) := hbc.trans_le (min_le_right _ _)
    obtain ⟨q, hq, _, hagree⟩ := mild_agree_short_prefix hn hΩ H P hUs hWs
      hb hb1 hbT hbS
      (ms_forcing_prefix_continuous hn hΩ H P hUs hbT)
      (ms_forcing_prefix_continuous hn hΩ H P hWs hbS)
    let r := min q (t - (a : ℝ))
    have hr : 0 < r := lt_min hq (sub_pos.mpr hat')
    have hrq : r ≤ q := min_le_left _ _
    have hrt : r ≤ t - (a : ℝ) := min_le_right _ _
    let z : I := ⟨r + (a : ℝ),
      ⟨by linarith only [hr, ha0], by linarith only [hrt]⟩⟩
    have hz : z ∈ Eeq := by
      change U (r + (a : ℝ)) = W (r + (a : ℝ))
      exact hagree r ⟨hr.le, hrq⟩
    have hh : (z : ℝ) ≤ (a : ℝ) := isMaxOn_iff.mp hmax z hz
    change r + (a : ℝ) ≤ (a : ℝ) at hh
    exfalso
    linarith only [hh, hr]
end
end Chemotaxis.HigherDim.Existence
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- Restriction to a shorter positive horizon preserves the strong mild class. -/
theorem mild_mono (H : NeumannHeat Ω φ) (P : Parameters)
    {T S : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (_hS : 0 < S) (hST : S ≤ T) (hU : IsMildSolution H P T f U) :
    IsMildSolution H P S f U := by
  have hco : Ico (0 : ℝ) S ⊆ Ico 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  have hoo : Ioo (0 : ℝ) S ⊆ Ioo 0 T :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hST⟩
  exact
    { initial := hU.initial
      continuous := hU.continuous.mono hco
      positive := fun t ht => hU.positive t (hco ht)
      c1 := fun t ht => hU.c1 t (hoo ht)
      c1_continuous := fun t ht =>
        (hU.c1_continuous t (hoo ht)).mono_left (nhdsWithin_mono t hoo)
      weighted := fun b hb hbS => hU.weighted b hb (hbS.trans_le hST)
      mild := fun t ht => hU.mild t (hco ht) }
/-- Positive prefixes, including their right endpoints, have continuous forcing. -/
 theorem mct_forcing_prefix_continuous (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T b : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hbT : b < T) :
    ContinuousOn (fun t => nonlinearForcing H P (U t)) (Ioc 0 b) := by
  apply continuousOn_of_locally_continuousOn
  intro t ht
  have ht0 : 0 < t := ht.1
  have htb : t ≤ b := ht.2
  have hhalf : 0 < t / 2 := by linarith
  have hhalf' : t / 2 < t := by linarith
  refine ⟨Ioi (t / 2), isOpen_Ioi, hhalf', ?_⟩
  apply (mild_forcing_continuous hn hΩ H P hU hhalf (by linarith) hbT).mono
  intro s hs
  exact ⟨hs.2.le, hs.1.2⟩
/-- M01: the exact Duhamel identity after a restart, before any use of classicality. -/
theorem mild_restart_identity
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (_hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    ∀ t ∈ Ico 0 (T - s),
      U (s + t) = H.op t (U s) +
        ∫ r in Ioc 0 t,
          H.op (t - r) (nonlinearForcing H P (U (s + r))) := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with hz | hp
  · subst t
    simp [H.spec.zero]
  · have hstT : s + t < T := by linarith only [ht.2]
    have hst : 0 < s + t := add_pos_of_nonneg_of_pos hs.1 hp
    let F : ℝ → KFun Ω := fun a => nonlinearForcing H P (U a)
    have hFc : ContinuousOn F (Ioc 0 (s + t)) :=
      mct_forcing_prefix_continuous hn hΩ H P hU hstT
    obtain ⟨A, B, hA, hB, hF⟩ :=
      mild_prefix_forcing_bound hn hΩ H P hU hst hstT
    have hEq : U (s + t) = evolutionFrom H 0 f F (s + t) := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using
        hU.mild (s + t) ⟨hst.le, hstT⟩
    have hEqS : U s = evolutionFrom H 0 f F s := by
      simpa only [evolutionFrom, sub_zero, duhamelFrom, F] using hU.mild s hs
    have hrestart := evolution_restart (a := s) (t := s + t) H hst hA hB
      hFc hF hs.1 (by linarith only [hp]) le_rfl f
    rw [← hEq, ← hEqS] at hrestart
    let G : ℝ → KFun Ω := fun a => H.op (s + t - a) (F a)
    have htrans : (∫ r in (0 : ℝ)..t, G (s + r)) =
        ∫ r in s..(s + t), G r := by
      simpa only [add_zero] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t) G s)
    have hle : s ≤ s + t := by linarith only [hp]
    have htrans' : (∫ r in Ioc 0 t, G (s + r)) =
        ∫ r in Ioo s (s + t), G r := by
      simpa only [intervalIntegral.integral_of_le hp.le,
        intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo] using htrans
    have hd : duhamelFrom H s F (s + t) =
        ∫ r in Ioc 0 t, H.op (t - r) (F (s + r)) := by
      unfold duhamelFrom
      change (∫ r in Ioo s (s + t), G r) = _
      rw [← htrans']
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r _
      change H.op (s + t - (s + r)) (F (s + r)) = H.op (t - r) (F (s + r))
      have he : s + t - (s + r) = t - r := by ring
      rw [he]
    have he : s + t - s = t := by ring
    rw [he, hd] at hrestart
    exact hrestart
/-- M01: positive-time slices can be used as new initial data in the same mild class. -/
theorem mild_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T s : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T) :
    IsMildSolution H P (T - s) (U s) (timeShift s U) := by
  have hmap0 : MapsTo (fun t : ℝ => s + t) (Ico 0 (T - s)) (Ico 0 T) := by
    intro t ht
    exact ⟨add_nonneg hs.1 ht.1, by linarith only [ht.2]⟩
  have hmap : MapsTo (fun t : ℝ => s + t) (Ioo 0 (T - s)) (Ioo 0 T) := by
    intro t ht
    exact ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
  have hc : Continuous (fun t : ℝ => s + t) := continuous_const.add continuous_id
  refine
    { initial := by simp [timeShift]
      continuous := hU.continuous.comp' hc.continuousOn hmap0
      positive := fun t ht => hU.positive (s + t) (hmap0 ht)
      c1 := fun t ht => hU.c1 (s + t) (hmap ht)
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    have hm : Tendsto (fun r : ℝ => s + r) (𝓝[Ioo 0 (T - s)] t)
        (𝓝[Ioo 0 T] (s + t)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmap
    exact (hU.c1_continuous (s + t) (hmap ht)).comp hm
  · intro b hb hbT
    have hsb : 0 < s + b := add_pos_of_nonneg_of_pos hs.1 hb
    have hsbT : s + b < T := by linarith only [hbT]
    obtain ⟨A, hA, hgrad⟩ := hU.weighted (s + b) hsb hsbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    have hst : s + t ∈ Ioc 0 (s + b) :=
      ⟨add_pos_of_nonneg_of_pos hs.1 ht.1, by linarith only [ht.2]⟩
    have htT : s + t ∈ Ioo 0 T := ⟨hst.1, hst.2.trans_lt hsbT⟩
    have hd : 0 ≤ supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) :=
      le_csSup (hU.c1 (s + t) htT).2.2 (Set.mem_insert 0 _)
    have hle : t ≤ s + t := by linarith only [hs.1]
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (U (s + t)))) ≤ A
    exact (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hle) hd).trans
      (hgrad (s + t) hst)
  · intro t ht
    change U (s + t) = H.op t (U s) +
      ∫ r in Ioo 0 t, H.op (t - r) (nonlinearForcing H P (U (s + r)))
    rw [← integral_Ioc_eq_integral_Ioo]
    exact mild_restart_identity hn hΩ H P hT hU hs t ht
/-- The square-root gradient budget survives a splice taken at a strictly positive
distance from the new initial time. -/
 theorem mct_splice_weighted
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r b : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    (hb : 0 < b) (hbL : b < s + S) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Ioc 0 b,
      Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (W t))) ≤ A := by
  by_cases hbr : b ≤ r
  · obtain ⟨A, hA, hgrad⟩ := hU.weighted b hb (hbr.trans_lt hrT)
    refine ⟨A, hA, ?_⟩
    intro t ht
    rw [hleft t (ht.2.trans_lt (hbr.trans_lt hrT)) (ht.2.trans_lt hbL)]
    exact hgrad t ht
  · have hrb : r < b := lt_of_not_ge hbr
    have hr0 : 0 < r := hs.1.trans_lt hsr
    have hsb : s < b := hsr.trans hrb
    have hbS : b - s < S := by linarith only [hbL]
    obtain ⟨A, hA, hgradA⟩ := hU.weighted r hr0 hrT
    obtain ⟨B, hB, hgradB⟩ := hV.weighted (b - s) (sub_pos.mpr hsb) hbS
    let K : ℝ := Real.sqrt b / Real.sqrt (r - s)
    have hK : 0 ≤ K := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hp : 0 < Real.sqrt (r - s) := Real.sqrt_pos.2 (sub_pos.mpr hsr)
    have hKmul : K * Real.sqrt (r - s) = Real.sqrt b := by
      dsimp only [K]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨A + K * B, add_nonneg hA (mul_nonneg hK hB), ?_⟩
    intro t ht
    have htL : t < s + S := ht.2.trans_lt hbL
    by_cases htr : t ≤ r
    · rw [hleft t (htr.trans_lt hrT) htL]
      exact (hgradA t ⟨ht.1, htr⟩).trans
        (le_add_of_nonneg_right (mul_nonneg hK hB))
    · have hrt : r < t := lt_of_not_ge htr
      have hst : s < t := hsr.trans hrt
      have ht' : t - s ∈ Ioc 0 (b - s) :=
        ⟨sub_pos.mpr hst, sub_le_sub_right ht.2 s⟩
      have htS : t - s ∈ Ioo 0 S := ⟨ht'.1, ht'.2.trans_lt hbS⟩
      let D : ℝ := supNorm Ω (dWithin Ω (ambient Ω (V (t - s))))
      have hD : 0 ≤ D := le_csSup (hV.c1 (t - s) htS).2.2 (Set.mem_insert 0 _)
      have hsqrt : Real.sqrt t ≤ K * Real.sqrt (t - s) := by
        calc
          _ ≤ Real.sqrt b := Real.sqrt_le_sqrt ht.2
          _ = K * Real.sqrt (r - s) := hKmul.symm
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (sub_le_sub_right hrt.le s)) hK
      rw [hright t hst.le htL]
      change Real.sqrt t * D ≤ A + K * B
      calc
        _ ≤ (K * Real.sqrt (t - s)) * D := mul_le_mul_of_nonneg_right hsqrt hD
        _ = K * (Real.sqrt (t - s) * D) := mul_assoc _ _ _
        _ ≤ K * B := mul_le_mul_of_nonneg_left (hgradB (t - s) ht') hK
        _ ≤ A + K * B := le_add_of_nonneg_left hA
/-- On each prefix crossing the cut, the glued forcing is continuous away from zero
and has a single integrable inverse-square-root majorant. -/
 theorem mct_splice_forcing_data (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r t : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    (_hrt : r < t) (htL : t < s + S) :
    ContinuousOn (fun q => nonlinearForcing H P (W q)) (Ioc 0 t) ∧
      ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
        ∀ q ∈ Ioc 0 t,
          ‖nonlinearForcing H P (W q)‖ ≤ A * q ^ (-(1 / 2 : ℝ)) + B := by
  have hr0 : 0 < r := hs.1.trans_lt hsr
  have htS : t - s < S := by linarith only [htL]
  have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
  have hm : MapsTo (fun q : ℝ => q - s) (Ioc s t) (Ioc 0 (t - s)) := by
    intro q hq
    exact ⟨sub_pos.mpr hq.1, sub_le_sub_right hq.2 s⟩
  have hFcV : ContinuousOn (fun q => nonlinearForcing H P (V (q - s))) (Ioc s t) :=
    (mct_forcing_prefix_continuous hn hΩ H P hV htS).comp' hc.continuousOn hm
  constructor
  · let R : ℝ := (r + T) / 2
    have hrR : r < R := by dsimp only [R]; linarith only [hrT]
    have hRT : R < T := by dsimp only [R]; linarith only [hrT]
    have hFcU := mct_forcing_prefix_continuous hn hΩ H P hU hRT
    apply continuousOn_of_locally_continuousOn
    intro q hq
    by_cases hqr : q ≤ r
    · refine ⟨Iio R, isOpen_Iio, hqr.trans_lt hrR, ?_⟩
      have hsub : Ioc (0 : ℝ) t ∩ Iio R ⊆ Ioc 0 R :=
        fun _ hz => ⟨hz.1.1, hz.2.le⟩
      apply (hFcU.mono hsub).congr
      intro z hz
      change nonlinearForcing H P (W z) = nonlinearForcing H P (U z)
      rw [hleft z (lt_trans hz.2 hRT) (hz.1.2.trans_lt htL)]
    · have hsq : s < q := hsr.trans (lt_of_not_ge hqr)
      refine ⟨Ioi s, isOpen_Ioi, hsq, ?_⟩
      have hsub : Ioc (0 : ℝ) t ∩ Ioi s ⊆ Ioc s t :=
        fun _ hz => ⟨hz.2, hz.1.2⟩
      apply (hFcV.mono hsub).congr
      intro z hz
      change nonlinearForcing H P (W z) = nonlinearForcing H P (V (z - s))
      rw [hright z hz.2.le (hz.1.2.trans_lt htL)]
  · obtain ⟨A, B, hA, hB, hUbd⟩ := mild_prefix_forcing_bound hn hΩ H P hU hr0 hrT
    have hsub : Icc r t ⊆ Ioc s t := fun _ hq => ⟨hsr.trans_le hq.1, hq.2⟩
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hFcV.mono hsub)
    refine ⟨A, B + |C|, hA, add_nonneg hB (abs_nonneg _), ?_⟩
    intro q hq
    have hqL : q < s + S := hq.2.trans_lt htL
    by_cases hqr : q ≤ r
    · rw [hleft q (hqr.trans_lt hrT) hqL]
      exact (hUbd q ⟨hq.1, hqr⟩).trans (by linarith only [abs_nonneg C])
    · have hrq : r < q := lt_of_not_ge hqr
      rw [hright q (hsr.trans hrq).le hqL]
      have hbd : ‖nonlinearForcing H P (V (q - s))‖ ≤ |C| :=
        (hC q ⟨hrq.le, hq.2⟩).trans (le_abs_self C)
      exact hbd.trans (by
        linarith only [hB, mul_nonneg hA (Real.rpow_nonneg hq.1.le (-(1 / 2 : ℝ)))])
/-- Overlap equality identifies both pieces of the Duhamel evolution of the splice.
The global forcing majorant is obtained independently of the desired mild equation. -/
 theorem mct_splice_mild_identity (hn : 0 < n)
    (hΩ : IsSmoothBoundedDomain Ω φ) (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hs : s ∈ Ico 0 T) (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    {t : ℝ} (ht : t ∈ Ico 0 (s + S)) :
    W t = H.op t f +
      ∫ q in Ioo (0 : ℝ) t, H.op (t - q) (nonlinearForcing H P (W q)) := by
  by_cases htr : t ≤ r
  · have htT : t < T := htr.trans_lt hrT
    rw [hleft t htT ht.2, hU.mild t ⟨ht.1, htT⟩]
    apply congrArg (fun v : KFun Ω => H.op t f + v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro q hq
    change H.op (t - q) (nonlinearForcing H P (U q)) =
      H.op (t - q) (nonlinearForcing H P (W q))
    rw [hleft q (hq.2.trans htT) (hq.2.trans ht.2)]
  · have hrt : r < t := lt_of_not_ge htr
    have hst : s < t := hsr.trans hrt
    have ht0 : 0 < t := hs.1.trans_lt hst
    have hsL : s < s + S := hst.trans ht.2
    let F : ℝ → KFun Ω := fun q => nonlinearForcing H P (W q)
    obtain ⟨hFc, A, B, hA, hB, hFbd⟩ :=
      mct_splice_forcing_data hn hΩ H P hU hV hs hsr hrT hleft hright hrt ht.2
    have hsEq : U s = evolutionFrom H 0 f F s := by
      rw [hU.mild s hs]
      unfold evolutionFrom duhamelFrom
      rw [sub_zero]
      apply congrArg (fun v : KFun Ω => H.op s f + v)
      apply setIntegral_congr_fun measurableSet_Ioo
      intro q hq
      change H.op (s - q) (nonlinearForcing H P (U q)) =
        H.op (s - q) (nonlinearForcing H P (W q))
      rw [hleft q (hq.2.trans hs.2) (hq.2.trans hsL)]
    let G : ℝ → KFun Ω := fun q => H.op (t - q) (F q)
    have hsum : s + (t - s) = t := by ring
    have htrans : (∫ q in (0 : ℝ)..(t - s), G (s + q)) =
        ∫ q in s..t, G q := by
      simpa only [add_zero, hsum] using
        (intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := t - s) G s)
    have htrans' : (∫ q in Ioo 0 (t - s), G (s + q)) = ∫ q in Ioo s t, G q := by
      simpa only [intervalIntegral.integral_of_le (sub_nonneg.mpr hst.le),
        intervalIntegral.integral_of_le hst.le, integral_Ioc_eq_integral_Ioo] using htrans
    have htail : duhamelFrom H s F t =
        ∫ q in Ioo (0 : ℝ) (t - s),
          H.op (t - s - q) (nonlinearForcing H P (V q)) := by
      change (∫ q in Ioo s t, G q) = _
      rw [← htrans']
      apply setIntegral_congr_fun measurableSet_Ioo
      intro q hq
      change H.op (t - (s + q)) (nonlinearForcing H P (W (s + q))) =
        H.op (t - s - q) (nonlinearForcing H P (V q))
      have hqL : s + q < s + S := by linarith only [hq.2, ht.2]
      have hsq : s ≤ s + q := by linarith only [hq.1]
      have he : s + q - s = q := by ring
      have he' : t - (s + q) = t - s - q := by ring
      rw [hright (s + q) hsq hqL, he, he']
    have hrestart := evolution_restart (F := F) (a := s) (t := t) H ht0 hA hB
      hFc hFbd hs.1 hst le_rfl f
    rw [← hsEq, htail] at hrestart
    have hVeq : W t = H.op (t - s) (U s) +
        ∫ q in Ioo (0 : ℝ) (t - s),
          H.op (t - s - q) (nonlinearForcing H P (V q)) := by
      rw [hright t hst.le ht.2]
      exact hV.mild (t - s) ⟨sub_nonneg.mpr hst.le, by linarith only [ht.2]⟩
    simpa only [evolutionFrom, duhamelFrom, sub_zero, F] using hVeq.trans hrestart.symm
/-- First-order time continuity can be checked in the two overlapping open time windows. -/
 theorem mct_splice_c1_continuous
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V W : ℝ → KFun Ω}
    (hU : IsMildSolution H P T f U) (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T)
    (hleft : ∀ q, q < T → q < s + S → W q = U q)
    (hright : ∀ q, s ≤ q → q < s + S → W q = V (q - s))
    {t : ℝ} (ht : t ∈ Ioo 0 (s + S)) :
    Tendsto (fun q => c1Norm Ω (ambient Ω (W q - W t)))
      (𝓝[Ioo 0 (s + S)] t) (𝓝 0) := by
  by_cases htr : t ≤ r
  · have htT : t < T := htr.trans_lt hrT
    have hnear : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q < T :=
      nhdsWithin_le_nhds (Iio_mem_nhds htT)
    have hev : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q ∈ Ioo 0 T := by
      filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqT
      exact ⟨hq.1, hqT⟩
    have hlim := (hU.c1_continuous t ⟨ht.1, htT⟩).mono_left (nhdsWithin_le_of_mem hev)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hnear] with q hq hqT
    rw [hleft q hqT hq.2, hleft t htT ht.2]
  · have hst : s < t := hsr.trans (lt_of_not_ge htr)
    have ht' : t - s ∈ Ioo 0 S :=
      ⟨sub_pos.mpr hst, by linarith only [ht.2]⟩
    have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
    have hmap : MapsTo (fun q : ℝ => q - s) (Ioo s (s + S)) (Ioo 0 S) := by
      intro q hq
      exact ⟨sub_pos.mpr hq.1, by linarith only [hq.2]⟩
    have hm : Tendsto (fun q : ℝ => q - s) (𝓝[Ioo s (s + S)] t)
        (𝓝[Ioo 0 S] (t - s)) :=
      hc.continuousWithinAt.tendsto_nhdsWithin hmap
    have hnear : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, s < q :=
      nhdsWithin_le_nhds (Ioi_mem_nhds hst)
    have hev : ∀ᶠ q in 𝓝[Ioo 0 (s + S)] t, q ∈ Ioo s (s + S) := by
      filter_upwards [self_mem_nhdsWithin, hnear] with q hq hsq
      exact ⟨hsq, hq.2⟩
    have hlim := ((hV.c1_continuous (t - s) ht').comp hm).mono_left
      (nhdsWithin_le_of_mem hev)
    refine hlim.congr' ?_
    filter_upwards [hev] with q hq
    simp only [Function.comp_apply, hright q hq.1.le hq.2, hright t hst.le ht.2]
/-- Splicing inside an overlap avoids a new differentiability corner. -/
theorem mild_splice
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T S s r : ℝ} {f : KFun Ω} {U V : ℝ → KFun Ω}
    (hT : 0 < T) (hS : 0 < S)
    (hU : IsMildSolution H P T f U)
    (hs : s ∈ Ico 0 T)
    (hV : IsMildSolution H P S (U s) V)
    (hsr : s < r) (hrT : r < T) (_hrS : r < s + S) :
    IsMildSolution H P (s + S) f (spliceAt s r U V) ∧
      ∀ t ∈ Ico 0 (min T (s + S)), spliceAt s r U V t = U t := by
  let W := spliceAt s r U V
  have hL : 0 < s + S := add_pos_of_nonneg_of_pos hs.1 hS
  have hUs := mild_restart hn hΩ H P hT hU hs
  have hover (q : ℝ) (hsq : s ≤ q) (hqT : q < T) (hqL : q < s + S) :
      U q = V (q - s) := by
    have hq : q - s ∈ Ico 0 (min (T - s) S) :=
      ⟨sub_nonneg.mpr hsq, lt_min (by linarith only [hqT])
        (by linarith only [hqL])⟩
    have he : s + (q - s) = q := by ring
    simpa only [timeShift, he] using
      mild_unique hn hΩ H P (sub_pos.mpr hs.2) hS hUs hV (q - s) hq
  have hleft (q : ℝ) (hqT : q < T) (hqL : q < s + S) : W q = U q := by
    change (if q ≤ r then U q else V (q - s)) = U q
    by_cases hqr : q ≤ r
    · rw [if_pos hqr]
    · rw [if_neg hqr]
      exact (hover q (hsr.trans (lt_of_not_ge hqr)).le hqT hqL).symm
  have hright (q : ℝ) (hsq : s ≤ q) (hqL : q < s + S) : W q = V (q - s) := by
    change (if q ≤ r then U q else V (q - s)) = V (q - s)
    by_cases hqr : q ≤ r
    · rw [if_pos hqr]
      exact hover q hsq (hqr.trans_lt hrT) hqL
    · rw [if_neg hqr]
  change IsMildSolution H P (s + S) f W ∧
    ∀ t ∈ Ico 0 (min T (s + S)), W t = U t
  refine ⟨?_, ?_⟩
  · refine
      { initial := (hleft 0 hT hL).trans hU.initial
        continuous := ?_
        positive := ?_
        c1 := ?_
        c1_continuous := fun t ht =>
          mct_splice_c1_continuous H P hU hV hsr hrT hleft hright ht
        weighted := fun b hb hbL =>
          mct_splice_weighted H P hU hV hs hsr hrT hleft hright hb hbL
        mild := fun t ht =>
          mct_splice_mild_identity hn hΩ H P hU hV hs hsr hrT hleft hright ht }
    · apply continuousOn_of_locally_continuousOn
      intro t ht
      by_cases htr : t ≤ r
      · refine ⟨Iio T, isOpen_Iio, htr.trans_lt hrT, ?_⟩
        have hsub : Ico 0 (s + S) ∩ Iio T ⊆ Ico 0 T :=
          fun _ hq => ⟨hq.1.1, hq.2⟩
        apply (hU.continuous.mono hsub).congr
        intro q hq
        exact hleft q hq.2 hq.1.2
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        refine ⟨Ioi s, isOpen_Ioi, hst, ?_⟩
        have hc : Continuous (fun q : ℝ => q - s) := continuous_id.sub continuous_const
        have hm : MapsTo (fun q : ℝ => q - s) (Ico 0 (s + S) ∩ Ioi s) (Ico 0 S) := by
          intro q hq
          exact ⟨sub_nonneg.mpr hq.2.le, by linarith only [hq.1.2]⟩
        apply (hV.continuous.comp' hc.continuousOn hm).congr
        intro q hq
        exact hright q hq.2.le hq.1.2
    · intro t ht x
      by_cases htr : t ≤ r
      · have htT : t < T := htr.trans_lt hrT
        rw [hleft t htT ht.2]
        exact hU.positive t ⟨ht.1, htT⟩ x
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        rw [hright t hst.le ht.2]
        exact hV.positive (t - s)
          ⟨sub_nonneg.mpr hst.le, by linarith only [ht.2]⟩ x
    · intro t ht
      by_cases htr : t ≤ r
      · have htT : t < T := htr.trans_lt hrT
        rw [hleft t htT ht.2]
        exact hU.c1 t ⟨ht.1, htT⟩
      · have hst : s < t := hsr.trans (lt_of_not_ge htr)
        rw [hright t hst.le ht.2]
        exact hV.c1 (t - s) ⟨sub_pos.mpr hst, by linarith only [ht.2]⟩
  · intro t ht
    exact hleft t (ht.2.trans_le (min_le_left _ _)) (ht.2.trans_le (min_le_right _ _))
/-- A positive continuous datum has at least one reachable horizon. -/
theorem reachableHorizons_nonempty
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    (reachableHorizons H P f).Nonempty := by
  obtain ⟨δ, hδ, hf⟩ := hf
  let M : ℝ := max δ ‖f‖
  have hδM : δ ≤ M := le_max_left _ _
  have hband : InValueBand δ M f := by
    intro x
    exact ⟨hf x, (BoundedContinuousFunction.apply_le_norm f x).trans
      (le_max_right _ _)⟩
  obtain ⟨τ, hτ, _, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  obtain ⟨U, hU, _⟩ := hex f hband
  exact ⟨τ, hτ, U, hU⟩
/-- Uniqueness identifies the coherent choice with every existing trajectory. -/
theorem coherentTrajectory_agrees
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U) :
    ∀ t ∈ Ico 0 T, coherentTrajectory H P f t = U t := by
  intro t ht
  have hex : ∃ V : ℝ → KFun Ω, ∃ R : ℝ,
      0 < R ∧ t < R ∧ IsMildSolution H P R f V :=
    ⟨U, T, hT, ht.2, hU⟩
  unfold coherentTrajectory
  rw [dif_pos hex]
  obtain ⟨R, hR, htR, hV⟩ := Classical.choose_spec hex
  exact mild_unique hn hΩ H P hR hT hV hU t ⟨ht.1, lt_min htR ht.2⟩
/-- The coherent union is mild on every reachable interval. -/
theorem coherentTrajectory_mild_at_reachable
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} (hT : T ∈ reachableHorizons H P f) :
    IsMildSolution H P T f (coherentTrajectory H P f) := by
  obtain ⟨hT, U, hU⟩ := hT
  let W := coherentTrajectory H P f
  have he : EqOn W U (Ico 0 T) :=
    coherentTrajectory_agrees hn hΩ H P hT hU
  refine
    { initial := (he ⟨le_rfl, hT⟩).trans hU.initial
      continuous := hU.continuous.congr he
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht x
    change 0 < W t x
    rw [he ht]
    exact hU.positive t ht x
  · intro t ht
    change C1Regular Ω (ambient Ω (W t))
    rw [he ⟨ht.1.le, ht.2⟩]
    exact hU.c1 t ht
  · intro t ht
    change Tendsto (fun s => c1Norm Ω (ambient Ω (W s - W t)))
      (𝓝[Ioo 0 T] t) (𝓝 0)
    refine (hU.c1_continuous t ht).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [he ⟨hs.1.le, hs.2⟩, he ⟨ht.1.le, ht.2⟩]
  · intro b hb hbT
    obtain ⟨A, hA, hgrad⟩ := hU.weighted b hb hbT
    refine ⟨A, hA, ?_⟩
    intro t ht
    change Real.sqrt t * supNorm Ω (dWithin Ω (ambient Ω (W t))) ≤ A
    rw [he ⟨ht.1.le, ht.2.trans_lt hbT⟩]
    exact hgrad t ht
  · intro t ht
    change W t = H.op t f +
      ∫ s in Ioo 0 t, H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ht, hU.mild t ht]
    apply congrArg (fun v : KFun Ω => H.op t f + v)
    apply setIntegral_congr_fun measurableSet_Ioo
    intro s hs
    change H.op (t - s) (nonlinearForcing H P (U s)) =
      H.op (t - s) (nonlinearForcing H P (W s))
    rw [he ⟨hs.1.le, hs.2.trans ht.2⟩]
/-- A bounded reachable set has a strictly positive supremum. -/
theorem finiteReachableHorizon_pos
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    0 < finiteReachableHorizon H P f := by
  obtain ⟨T, hT⟩ := reachableHorizons_nonempty hn hΩ H P f hf
  have hT0 : 0 < T := hT.1
  exact hT0.trans_le (le_csSup hb hT)
/-- Every time strictly below the finite supremum is crossed by a reachable horizon. -/
theorem finiteReachableHorizon_approx
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (_hb : BddAbove (reachableHorizons H P f)) :
    ∀ s < finiteReachableHorizon H P f,
      ∃ T ∈ reachableHorizons H P f, s < T := by
  intro s hs
  exact exists_lt_of_lt_csSup (reachableHorizons_nonempty hn hΩ H P f hf) hs
/-- M02: the coherent union is mild on the entire finite maximal interval. -/
theorem coherentTrajectory_mild_finite
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x)
    (hb : BddAbove (reachableHorizons H P f)) :
    IsMildSolution H P (finiteReachableHorizon H P f) f
      (coherentTrajectory H P f) := by
  let L := finiteReachableHorizon H P f
  let W := coherentTrajectory H P f
  have hL : 0 < L := finiteReachableHorizon_pos hn hΩ H P f hf hb
  have hp (a : ℝ) (ha : a < L) :
      ∃ R : ℝ, a < R ∧ IsMildSolution H P R f W := by
    obtain ⟨R, hR, haR⟩ := finiteReachableHorizon_approx hn hΩ H P f hf hb a ha
    exact ⟨R, haR, coherentTrajectory_mild_at_reachable hn hΩ H P hR⟩
  obtain ⟨R₀, _, h₀⟩ := hp 0 hL
  have hnear (t R : ℝ) (htR : t < R) (J : Set ℝ) :
      ∀ᶠ z in 𝓝[J] t, z < R :=
    nhdsWithin_le_nhds (Iio_mem_nhds htR)
  change IsMildSolution H P L f W
  refine
    { initial := h₀.initial
      continuous := ?_
      positive := ?_
      c1 := ?_
      c1_continuous := ?_
      weighted := ?_
      mild := ?_ }
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.continuous t ⟨ht.1, htR⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ico 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.positive t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.c1 t ⟨ht.1, htR⟩
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    apply (hR.c1_continuous t ⟨ht.1, htR⟩).mono_left
    apply nhdsWithin_le_of_mem
    filter_upwards [self_mem_nhdsWithin, hnear t R htR (Ioo 0 L)] with z hz hzR
    exact ⟨hz.1, hzR⟩
  · intro b hb0 hbL
    obtain ⟨R, hbR, hR⟩ := hp b hbL
    exact hR.weighted b hb0 hbR
  · intro t ht
    obtain ⟨R, htR, hR⟩ := hp t ht.2
    exact hR.mild t ⟨ht.1, htR⟩
/-- The finite supremum cannot be exceeded by another positive mild solution. -/
theorem finiteReachableHorizon_maximal
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → finiteReachableHorizon H P f < T →
      ¬ ∃ U : ℝ → KFun Ω, IsMildSolution H P T f U := by
  intro T hT hlt h
  obtain ⟨U, hU⟩ := h
  have hmem : T ∈ reachableHorizons H P f := ⟨hT, U, hU⟩
  exact (not_lt_of_ge (le_csSup hb hmem)) hlt
/-- M02: an unbounded reachable set gives one coherent global mild trajectory. -/
theorem coherentTrajectory_mild_global
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters) (f : KFun Ω)
    (hb : ¬ BddAbove (reachableHorizons H P f)) :
    ∀ T, 0 < T → IsMildSolution H P T f (coherentTrajectory H P f) := by
  intro T hT
  have hex : ∃ R ∈ reachableHorizons H P f, T < R := by
    by_contra h
    apply hb
    refine ⟨T, ?_⟩
    intro R hR
    by_contra hle
    exact h ⟨R, hR, lt_of_not_ge hle⟩
  obtain ⟨R, hR, hTR⟩ := hex
  exact mild_mono H P hT hTR.le
    (coherentTrajectory_mild_at_reachable hn hΩ H P hR)
/-- M03: a common range band gives a common restart lifetime, before the datum is chosen. -/
theorem uniform_restart
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧
      ∀ f : KFun Ω, (∀ x, δ ≤ f x ∧ f x ≤ M) →
        ∃ U : ℝ → KFun Ω, IsMildSolution H P τ f U := by
  obtain ⟨τ, hτ, hτ1, hex⟩ := exists_positive_mild hn hΩ H P hδ hδM
  refine ⟨τ, hτ, hτ1, ?_⟩
  intro f hf
  obtain ⟨U, hU, _⟩ := hex f hf
  exact ⟨U, hU⟩
/-- Uniform restart and overlap uniqueness extend any trajectory from a band-valued slice. -/
theorem extend_from_band
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {δ M : ℝ} (hδ : 0 < δ) (hδM : δ ≤ M) :
    ∃ τ : ℝ, 0 < τ ∧
      ∀ (T : ℝ) (f : KFun Ω) (U : ℝ → KFun Ω),
        0 < T → IsMildSolution H P T f U →
        ∀ s ∈ Ico 0 T, (∀ x, δ ≤ U s x ∧ U s x ≤ M) →
          ∃ W : ℝ → KFun Ω,
            IsMildSolution H P (s + τ) f W ∧
              ∀ t ∈ Ico 0 (min T (s + τ)), W t = U t := by
  obtain ⟨τ, hτ, _, hex⟩ := uniform_restart hn hΩ H P hδ hδM
  refine ⟨τ, hτ, ?_⟩
  intro T f U hT hU s hs hband
  obtain ⟨V, hV⟩ := hex (U s) hband
  let d := min (T - s) τ
  let r := s + d / 2
  have hd : 0 < d := lt_min (sub_pos.mpr hs.2) hτ
  have hdT : d ≤ T - s := min_le_left _ _
  have hdτ : d ≤ τ := min_le_right _ _
  have hsr : s < r := by
    change s < s + d / 2
    linarith only [hd]
  have hrT : r < T := by
    change s + d / 2 < T
    linarith only [hd, hdT]
  have hrτ : r < s + τ := by
    change s + d / 2 < s + τ
    linarith only [hd, hdτ]
  exact ⟨spliceAt s r U V, mild_splice hn hΩ H P hT hτ hU hs hV hsr hrT hrτ⟩
end Chemotaxis.HigherDim.Existence
end
end

section
open MeasureTheory Set Filter Topology
noncomputable section
namespace Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}
/-- M04: a finite maximal mild horizon forces eventual escape from every positive band. -/
theorem finite_mild_escapes_bands
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    {T : ℝ} {f : KFun Ω} {U : ℝ → KFun Ω}
    (hT : 0 < T) (hU : IsMildSolution H P T f U)
    (hmax : ∀ S, T < S →
      ¬ ∃ V : ℝ → KFun Ω, IsMildSolution H P S f V) :
    EscapesPositiveBands Ω T (fun t => ambient Ω (U t)) := by
  intro δ hδ M
  obtain ⟨τ, hτ, hext⟩ := extend_from_band hn hΩ H P (M := max δ M)
    hδ (le_max_left δ M)
  let s := max 0 (T - τ / 2)
  have hs : s ∈ Ico 0 T := by
    change 0 ≤ max 0 (T - τ / 2) ∧ max 0 (T - τ / 2) < T
    exact ⟨le_max_left _ _, max_lt_iff.mpr ⟨hT, by linarith only [hτ]⟩⟩
  refine ⟨s, hs, ?_⟩
  intro t ht hband
  have htT : t ∈ Ico 0 T := ⟨hs.1.trans ht.1.le, ht.2⟩
  have hband' : ∀ x : ↥(closure Ω), δ ≤ U t x ∧ U t x ≤ max δ M := by
    intro x
    have h := hband x x.property
    change δ ≤ ambient Ω (U t) (x : E n) ∧ ambient Ω (U t) (x : E n) ≤ M at h
    rw [ambient_apply (U t) x.property] at h
    exact ⟨h.1, h.2.trans (le_max_right δ M)⟩
  obtain ⟨W, hW, _⟩ := hext T f U hT hU t htT hband'
  have hst : T - τ / 2 ≤ s := le_max_right _ _
  have hlong : T < t + τ := by linarith only [hst, ht.1, hτ]
  exact hmax (t + τ) hlong ⟨W, hW⟩
/-- Eventual escape from every positive band implies the requested endpoint disjunction. -/
theorem endpointAlternative_of_band_escape
    {T : ℝ} (_hT : 0 < T) {u : ℝ → Scalar n}
    (hescape : EscapesPositiveBands Ω T u) :
    EndpointAlternative Ω T u := by
  classical
  unfold EndpointAlternative
  by_cases hu : UnboundedNear Ω T u
  · exact Or.inl hu
  · right
    by_contra hl
    unfold UnboundedNear at hu
    unfold ArbitrarilySmallNear at hl
    push Not at hu hl
    obtain ⟨K, s, hs, hupper⟩ := hu
    obtain ⟨δ, hδ, r, hr, hlower⟩ := hl
    obtain ⟨q, hq, hescape'⟩ := hescape δ hδ K
    let m := max q (max s r)
    have hm : m < T := max_lt_iff.mpr ⟨hq.2, max_lt_iff.mpr ⟨hs.2, hr.2⟩⟩
    let t := (m + T) / 2
    have hmt : m < t := by dsimp only [t]; linarith only [hm]
    have htT : t < T := by dsimp only [t]; linarith only [hm]
    have hqt : q < t := (le_max_left q (max s r)).trans_lt hmt
    have hst : s < t := by
      calc
        s ≤ max s r := le_max_left _ _
        _ ≤ m := le_max_right _ _
        _ < t := hmt
    have hrt : r < t := by
      calc
        r ≤ max s r := le_max_right _ _
        _ ≤ m := le_max_right _ _
        _ < t := hmt
    exact hescape' t ⟨hqt, htT⟩
      (fun x hx => ⟨hlower t ⟨hrt, htT⟩ x hx, hupper t ⟨hst, htT⟩ x hx⟩)
/-- M05: export the coherent mild construction using an already constructed heat operator. -/
theorem exists_maximal_solution_of_heat
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (H : NeumannHeat Ω φ) (P : Parameters)
    (f : KFun Ω) (hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x) :
    Nonempty (MaximalSolution Ω φ P (ambient Ω f)) := by
  classical
  let U := coherentTrajectory H P f
  by_cases hb : BddAbove (reachableHorizons H P f)
  · let T := finiteReachableHorizon H P f
    have hT : 0 < T := finiteReachableHorizon_pos hn hΩ H P f hf hb
    have hU : IsMildSolution H P T f U :=
      coherentTrajectory_mild_finite hn hΩ H P f hf hb
    have hmax : ∀ S, T < S → ¬ ∃ W : ℝ → KFun Ω, IsMildSolution H P S f W := by
      intro S hTS
      exact finiteReachableHorizon_maximal H P f hb S (hT.trans hTS) hTS
    exact ⟨MaximalSolution.finite T
      (fun t => ambient Ω (U t)) (fun t => ambient Ω (signalValue H P (U t)))
      hT (mild_to_isSolution hn hΩ H P hT hU)
      (endpointAlternative_of_band_escape hT
        (finite_mild_escapes_bands hn hΩ H P hT hU hmax))⟩
  · refine ⟨MaximalSolution.global
      (fun t => ambient Ω (U t)) (fun t => ambient Ω (signalValue H P (U t))) ?_⟩
    intro T hT
    exact mild_to_isSolution hn hΩ H P hT
      (coherentTrajectory_mild_global hn hΩ H P f hb T hT)
/-- Changing only the exterior values of the initial datum preserves IsSolution. -/
theorem solution_initial_congr {P : Parameters} {T : ℝ}
    {f g : Scalar n} {u v : ℝ → Scalar n}
    (hfg : EqOn f g (closure Ω)) (h : IsSolution Ω φ P T f u v) :
    IsSolution Ω φ P T g u v := by
  exact
    { continuousOn := h.continuousOn
      initial := fun x hx => (h.initial x hx).trans (hfg hx)
      pos := h.pos
      contDiffOn := h.contDiffOn
      differentiableAt := h.differentiableAt
      continuousOn_deriv := h.continuousOn_deriv
      neumann := h.neumann
      signal := h.signal
      equation := h.equation }
/-- The exported existence assertion depends only on the initial values on the closure. -/
theorem maximalSolution_initial_congr {P : Parameters} {f g : Scalar n}
    (hfg : EqOn f g (closure Ω)) :
    Nonempty (MaximalSolution Ω φ P f) ↔
      Nonempty (MaximalSolution Ω φ P g) := by
  have hforward (a b : Scalar n) (hab : EqOn a b (closure Ω))
      (h : Nonempty (MaximalSolution Ω φ P a)) :
      Nonempty (MaximalSolution Ω φ P b) := by
    obtain ⟨w⟩ := h
    cases w with
    | finite T u v hp hs ha =>
      exact ⟨MaximalSolution.finite T u v hp (solution_initial_congr hab hs) ha⟩
    | global u v hs =>
      exact ⟨MaximalSolution.global u v (fun T hT => solution_initial_congr hab (hs T hT))⟩
  exact ⟨hforward f g hfg, hforward g f hfg.symm⟩
end Chemotaxis.HigherDim.Existence
end
end

open MeasureTheory Set Filter Topology
open Chemotaxis
open Chemotaxis.HigherDim
open Chemotaxis.HigherDim.Existence
variable {n : ℕ} {Ω : Set (E n)} {φ : Scalar n}

theorem solution
    (hn : 0 < n) (hΩ : IsSmoothBoundedDomain Ω φ)
    (P : Parameters) (u₀ : Scalar n)
    (hcont : ContinuousOn u₀ (closure Ω))
    (hpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ u₀ x) :
    Nonempty (MaximalSolution Ω φ P u₀) := by
  let f : KFun Ω := restrictContinuous hΩ u₀ hcont
  have hf : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
    obtain ⟨δ, hδ, hu⟩ := hpos
    exact ⟨δ, hδ, fun x => hu x x.property⟩
  have hrep : EqOn (ambient Ω f) u₀ (closure Ω) := by
    intro x hx
    exact ambient_apply f hx
  obtain ⟨H⟩ := exists_neumannHeat hn hΩ
  exact (maximalSolution_initial_congr hrep).1
    (exists_maximal_solution_of_heat hn hΩ H P f hf)

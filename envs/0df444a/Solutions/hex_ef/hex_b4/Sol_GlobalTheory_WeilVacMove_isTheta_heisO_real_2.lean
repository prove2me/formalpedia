-- Prove2me | solution 2 for GlobalTheory.WeilVacMove.isTheta_heisO_real
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-30T03:28:20.355891+00:00
-- url     : https://prove2.me/submissions/3a33ae12-d363-4c56-95d2-300c32ab0fa2

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SymplecticRealPartVanish
import Definitions.hex_dd.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothIffRealCoordinatesAndRealLines
import Definitions.hex_1b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfHeisenbergLevelAndSmooth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HasDerivAtZeroAndIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff Topology
open GlobalTheory GlobalTheory.WeilVacMove
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FockCompare
variable {D : D7}
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
variable {θ : InfFam D} {σ : (D.what₂.Tau → ℂ) →+ AE D}
theorem trace_one_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (e : E) :
    Algebra.trace R (R ⊗[F] E) (1 ⊗ₜ e) = algebraMap F R (Algebra.trace F E e) := by
  classical
  let b := Module.Free.chooseBasis F E
  rw [Algebra.trace_eq_matrix_trace (Algebra.TensorProduct.basis R b), Algebra.trace_eq_matrix_trace b,
    Matrix.trace, Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Algebra.leftMulMatrix_eq_repr_mul, Algebra.TensorProduct.tmul_mul_tmul]

theorem trace_tmul_aux {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (R : Type) [CommRing R] [Algebra F R] (r : R) (e : E) :
    Algebra.trace R (R ⊗[F] E) (r ⊗ₜ e) = r * algebraMap F R (Algebra.trace F E e) := by
  have : (r ⊗ₜ e : R ⊗[F] E) = r • (1 ⊗ₜ e) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [this, map_smul, trace_one_tmul_aux, smul_eq_mul]

theorem trace_map_baseChange_aux {F E R R' : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
    (f : R →ₐ[F] R') (z : R ⊗[F] E) :
    f (Algebra.trace R (R ⊗[F] E) z) =
      Algebra.trace R' (R' ⊗[F] E) (Algebra.TensorProduct.map f (AlgHom.id F E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [trace_tmul_aux]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_cA_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (z : AE D) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (cA D z) =
      Algebra.TensorProduct.map (AlgHom.id D.host.F R) D.sp.cm.sig
        (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r e => simp [cA, sigR]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem part_hO_zero_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (hO S T x y) = 0 := by
  unfold hO
  simp only [map_sum, map_mul]
  rcases h with h | h
  · have hx : ∀ d a, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (x d a) = 0 :=
      fun d a => by simpa using congrFun (congrFun h d) a
    simp [hx]
  · have hy : ∀ c b, Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E) (y c b) = 0 :=
      fun c b => by simpa using congrFun (congrFun h c) b
    simp [part_cA_aux, hy]

theorem part_symplO_aux (D : D7) {R : Type} [CommRing R] [Algebra D.host.F R]
    [FiniteDimensional D.host.F D.host.E]
    (f : AF D.host.F →ₐ[D.host.F] R) (S T : HSp D) (x y : WO S T)
    (h : x.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0 ∨
      y.map (Algebra.TensorProduct.map f (AlgHom.id D.host.F D.host.E)) = 0) :
    f (symplO S T x y) = 0 := by
  unfold symplO
  rw [trace_map_baseChange_aux, map_mul, part_hO_zero_aux D f S T x y h, mul_zero, map_zero]

theorem fst_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0) : fstA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (fstA D.host.F) S T x y h

theorem snd_symplO_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : sndA D.host.F (symplO S T x y) = 0 := by
  haveI : FiniteDimensional D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ D.host.F D.host.E
  exact part_symplO_aux D (sndA D.host.F) S T x y h

theorem symplO_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplO S T x y = 0 := by
  have a := fst_symplO_aux D S T x y h1
  have b := snd_symplO_aux D S T x y h2
  exact Prod.ext a b

theorem symplOH_eq_zero_aux (D : D7) (S T : HSp D) (x y : WO S T)
    (h1 : x.map (infPart D) = 0 ∨ y.map (infPart D) = 0)
    (h2 : x.map (finPart D) = 0 ∨ y.map (finPart D) = 0) : symplOH S T x y = 0 := by
  unfold symplOH; rw [symplO_eq_zero_aux D S T x y h1 h2, mul_zero]


theorem symplOH_add_right_aux (D : D7) (S T : HSp D) (x y y' : WO S T) :
    symplOH S T x (y + y') = symplOH S T x y + symplOH S T x y' := by
  unfold symplOH symplO hO
  simp only [Matrix.add_apply, map_add, add_mul, mul_add, Finset.sum_add_distrib]
theorem solution (hψ : IsStdChar D ψ (-1)) {v : WO S T} (hv : v.map (finPart D) = 0) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (heisO ψ S T v f) := by
  obtain ⟨hq, ⟨U, hU, hUl⟩, hc, hs⟩ := hf
  have hneg : ∀ x, ψ x * ψ (-x) = 1 := fun x => by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have hcont : Continuous fun u : WO S T => symplOH S T u v := by
    simp only [symplOH, symplO, hO, Finset.mul_sum, map_sum]
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_finset_sum _ fun k _ => continuous_finset_sum _ fun l _ => ?_
    refine continuous_const.mul ?_
    have h1 : Continuous fun z : AE D => Algebra.trace (AF D.host.F) (AE D)
        (incA D D.host.xi0 * (incA D (S.gram⁻¹ i j) * cA D (v k j) * incA D (T.gram k l)) * z) :=
      IsModuleTopology.continuous_of_linearMap
        ((Algebra.trace (AF D.host.F) (AE D)).comp (LinearMap.mulLeft (AF D.host.F)
          (incA D D.host.xi0 * (incA D (S.gram⁻¹ i j) * cA D (v k j) * incA D (T.gram k l)))))
    have := h1.comp ((continuous_apply i).comp (continuous_apply l) : Continuous fun u : WO S T => u l i)
    refine this.congr fun u => ?_
    simp only [Function.comp, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro γ w
    simp only [heisO]
    rw [add_assoc, hq, symplOH_add_left, symplOH_add_right_aux, neg_add, AddChar.map_add_eq_mul,
      AddChar.map_add_eq_mul]
    have := hneg (symplOH S T (ratW T S γ) v)
    linear_combination (ψ (symplOH S T w v) * ψ (-symplOH S T (ratW T S γ) w) * f (w + v)) * this
  · refine ⟨U, hU, ?_⟩
    intro u huU hu
    have hfu := hUl u huU hu
    funext w
    have e1 := congrFun hfu (w + v)
    simp only [heisO] at e1 ⊢
    rw [← e1, symplOH_add_left, symplOH_add_left, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul,
      symplOH_eq_zero_aux D S T u v (Or.inl hu) (Or.inr hv),
      symplOH_eq_zero_aux D S T v u (Or.inr hu) (Or.inl hv), add_right_comm w u v]
    ring
  · exact (hψ.1.1.comp hcont).mul (hc.comp (continuous_id.add continuous_const))
  · intro k L hL hLf w
    obtain ⟨⟨θ, hθ⟩, hstd⟩ := hψ.2
    have hpsi := hstd θ hθ
    let φ : (Fin k → ℝ) →+ ℂ :=
      { toFun := fun t => ∑ ρ, θ ρ (fstA D.host.F (symplOH S T (L t) v) ⊗ₜ[D.host.F] (1 : D.host.E))
        map_zero' := by simp [symplOH_zero_left]
        map_add' := by
          intro t t'
          simp only [map_add, symplOH_add_left, TensorProduct.add_tmul, Finset.sum_add_distrib] }
    have hφc : Continuous φ := by
      refine continuous_finset_sum _ fun ρ _ => ?_
      exact (hθ ρ).2.comp ((@continuous_fst (Ainf D.host.F) (Af D.host.F) _ _).comp (hcont.comp hL))
    have hsm : ContDiff ℝ ∞ φ := (φ.toRealLinearMap hφc).contDiff
    have hpt : ∀ t, ψ (symplOH S T (L t) v) =
        Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * φ t) := by
      intro t
      have hsnd : sndA D.host.F (symplOH S T (L t) v) = 0 := by
        rw [symplOH, map_mul, snd_symplO_aux D S T (L t) v (Or.inl (hLf t)), mul_zero]
      have : symplOH S T (L t) v = pairA D.host.F (fstA D.host.F (symplOH S T (L t) v)) 0 :=
        Prod.ext rfl hsnd
      rw [this]
      exact hpsi _
    have e : (fun t => heisO ψ S T v f (w + L t)) = fun t => ψ (symplOH S T w v) *
        (Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * φ t) * f ((w + v) + L t)) := by
      funext t
      simp only [heisO]
      rw [symplOH_add_left, AddChar.map_add_eq_mul, hpt t, add_right_comm]
      ring
    rw [e]
    exact contDiff_const.mul ((Complex.contDiff_exp.comp (contDiff_const.mul hsm)).mul
      (hs k L hL hLf (w + v)))


-- Prove2me | solution 2 for GlobalTheory.StraightEv0.T1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:32:47.859378+00:00
-- url     : https://prove2.me/submissions/8b53b96e-fd11-46c1-9922-c27a7fa48bfc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_8f.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalTranslateQuasiInvariant
import Definitions.hex_8e.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniqueness
import Definitions.hex_b7.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCoordinatesEvalZeroFormMemAdmissible
import Definitions.hex_f0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairRestrictionThetaStatement
import Definitions.hex_57.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalFStatement
import Definitions.hex_b6.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterInvariantAdelicFormEqMulEvalZeroStatement
import Definitions.hex_79.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitiveStatement
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerCompositionStatement
import Definitions.hex_fc.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanBaseChangeOfAnnihilatorStatement
import Definitions.hex_70.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticGeneratorPreservesFormStatement
import Definitions.hex_9c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedLagrangianOrthogonalDescentStatement
import Definitions.hex_8c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneRestriction
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.StraightEv0
theorem _root_.solution : ∀ (F R : Type) [Field F] [CommRing R] [Algebra F R] (κ : Type) [Fintype κ] (A : Set (κ → F)) (x : κ → R),
    (∀ y : κ → F, (∀ a ∈ A, a ⬝ᵥ y = 0) → x ⬝ᵥ (fun i => algebraMap F R (y i)) = 0) →
    x ∈ Submodule.span R ((fun a : κ → F => fun i => algebraMap F R (a i)) '' A) := by
  intro F R _ _ _ κ _ A x hx
  classical
  obtain ⟨b, hbA, hbspan, hbli⟩ := exists_linearIndependent F A
  have hbfin : b.Finite := hbli.setFinite
  haveI : Fintype b := hbfin.fintype
  let ι : (κ → F) → (κ → R) := fun a i => algebraMap F R (a i)
  let Ψ : (κ → F) →ₗ[F] (b → F) :=
    { toFun := fun y s => (s : κ → F) ⬝ᵥ y
      map_add' := by intro y z; funext s; simp [dotProduct_add]
      map_smul' := by intro c y; funext s; simp [dotProduct_smul] }
  let φ : (κ → F) →ₗ[F] R :=
    { toFun := fun y => x ⬝ᵥ ι y
      map_add' := by intro y z; simp [ι, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c y; simp [ι, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_left_comm] }
  have hker : LinearMap.ker Ψ ≤ LinearMap.ker φ := by
    intro y hy
    rw [LinearMap.mem_ker] at hy ⊢
    apply hx
    intro a ha
    let Ly : (κ → F) →ₗ[F] F :=
      { toFun := fun a => a ⬝ᵥ y
        map_add' := by intro u v; simp [add_dotProduct]
        map_smul' := by intro c u; simp [smul_dotProduct] }
    have hb : b ⊆ LinearMap.ker Ly := by
      intro s hs
      have := congrFun hy ⟨s, hs⟩
      simpa [Ψ, Ly] using this
    have : a ∈ LinearMap.ker Ly := by
      have h1 : Submodule.span F b ≤ LinearMap.ker Ly := Submodule.span_le.2 hb
      rw [hbspan] at h1
      exact h1 (Submodule.subset_span ha)
    simpa [Ly] using this
  let ψ1 : LinearMap.range Ψ →ₗ[F] R := ((LinearMap.ker Ψ).liftQ φ hker).comp Ψ.quotKerEquivRange.symm.toLinearMap
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ψ1
  have hfac : ∀ y, φ y = ψ (Ψ y) := by
    intro y
    have := congrArg (fun g => g ⟨Ψ y, LinearMap.mem_range_self Ψ y⟩) hψ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
    rw [this]
    simp [ψ1, LinearMap.quotKerEquivRange_symm_apply_image]
  have hx_eq : x = ∑ s : b, ψ (Pi.single s 1) • ι (s : κ → F) := by
    funext i
    have h1 : φ (Pi.single i 1) = x i := by
      simp [φ, ι, dotProduct, Pi.single_apply]
    have h2 : Ψ (Pi.single i 1) = ∑ s : b, ((s : κ → F) i) • (Pi.single s (1 : F) : b → F) := by
      funext t
      simp [Ψ, dotProduct, Pi.single_apply, Finset.sum_apply]
    rw [← h1, hfac, h2, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ι]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Algebra.smul_def, mul_comm]
  rw [hx_eq]
  refine Submodule.sum_mem _ (fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hbA s.2, rfl⟩))

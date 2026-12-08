-- Prove2me | solution 1 for GlobalTheory.Petersson.contDiffAt_invL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T03:57:18.695976+00:00
-- url     : https://prove2.me/submissions/d23d9812-dd79-4c5e-a805-4879e634f414

import Mathlib
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeL2InnerProduct
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
import Definitions.hex_4d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLieSmoothingMemSmoothAdelicFunctions
import Definitions.hex_98.hex_73.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemBddFormsOfWithSmoothings
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host Filter Topology
open scoped ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.Petersson
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
variable {ω : HChar E} {φ ψ F : GA E a → ℂ}
variable (μ : Measure (GA E a)) [μ.IsHaarMeasure]
open GlobalTheory.CuspQuot GlobalTheory.AutGrowth
variable (ν : Measure (Lie E a)) [ν.IsAddHaarMeasure] {α β : Lie E a → ℂ}
omit [IsTotallyComplex E]
namespace GlobalTheory.Petersson
theorem _root_.solution {x : Lie E a} (h : x ∈ invSet E a) : ContDiffAt ℝ (⊤ : ℕ∞) invL x := by
  letI : NormedRing (Matrix (Fin a) (Fin a) (Cinf E)) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix (Fin a) (Fin a) (Cinf E)) := Matrix.linftyOpNormedAlgebra
  haveI : CompleteSpace (Matrix (Fin a) (Fin a) (Cinf E)) := FiniteDimensional.complete ℝ _
  let T : Matrix (Fin a) (Fin a) (Cinf E) →L[ℝ] Lie E a :=
    LinearMap.toContinuousLinearMap (LinearMap.id : Lie E a →ₗ[ℝ] Lie E a)
  let S : Lie E a →L[ℝ] Matrix (Fin a) (Fin a) (Cinf E) :=
    LinearMap.toContinuousLinearMap (LinearMap.id : Lie E a →ₗ[ℝ] Lie E a)
  have e : (invL : Lie E a → Lie E a) = fun x => T (Ring.inverse (S x)) :=
    funext fun x => Matrix.nonsing_inv_eq_ringInverse _
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) Ring.inverse (S x) := by
    have := contDiffAt_ringInverse (𝕜 := ℝ) (n := (⊤ : ℕ∞)) u
    rwa [hu] at this
  rw [e]
  exact T.contDiff.contDiffAt.comp x (h1.comp x S.contDiff.contDiffAt)
end GlobalTheory.Petersson

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZBeta.continuous_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:42:09.058124+00:00
-- url     : https://prove2.me/submissions/5a09225f-f731-42cf-aa01-1014078765b2

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_22.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEqStatement
import Definitions.hex_b3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelConjugation
import Definitions.hex_d5.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaCompactInduction
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix ValuativeRel GlobalTheory.SplitWeil
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZBeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.BZBeta
theorem _root_.solution {X : Type*} [TopologicalSpace X] {m : ℕ} (f : X → GL (Fin m) k)
    (hf : Continuous fun x => ((f x : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) : Continuous f := by
  refine Units.continuous_iff.2 ⟨hf, ?_⟩
  have h : (fun x => (((f x)⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k)) =
      fun x => (Matrix.det (f x : Matrix (Fin m) (Fin m) k))⁻¹ •
        Matrix.adjugate (f x : Matrix (Fin m) (Fin m) k) := by
    funext x
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv']
  show Continuous (fun x => (((f x)⁻¹ : GL (Fin m) k) : Matrix (Fin m) (Fin m) k))
  rw [h]
  have hd : ∀ x, Matrix.det (f x : Matrix (Fin m) (Fin m) k) ≠ 0 := fun x =>
    ((Matrix.isUnit_iff_isUnit_det _).1 (f x).isUnit).ne_zero
  exact (Continuous.inv₀ hf.matrix_det hd).smul hf.matrix_adjugate
end GlobalTheory.CompanionTheory.BZBeta

-- Prove2me | solution 1 for GlobalTheory.AdelicU.frameLat_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T01:26:41.889734+00:00
-- url     : https://prove2.me/submissions/5ddead2e-0f18-40f7-9d21-b132542e7768

import Mathlib
import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
namespace GlobalTheory.AdelicU
theorem _root_.solution {E : Type} [Field E] [NumberField E] [StarRing E] (V : HSpace E) : (frameLat V).FG := by
  have : frameLat V = V.L0.map (V.frame.equivFun.toLinearMap.restrictScalars (𝓞 E)) :=
    (Submodule.map_equiv_eq_comap_symm (V.frame.equivFun.restrictScalars (𝓞 E)) V.L0).symm
  rw [this]
  exact V.standardTuple_isLattice.fg.map _
end GlobalTheory.AdelicU

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.Coef.Lim.hermV_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T15:52:09.87375+00:00
-- url     : https://prove2.me/submissions/e7e47606-c166-4a37-8eda-5038bdf9f00b

import Mathlib
import Definitions.hex_52.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitHermOfDet
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_eb.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_MeasurableSetIntF
import Definitions.hex_f7.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinUnfoldingIdentity
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published.SiegelOneVector GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef
open scoped TensorProduct ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND GlobalTheory.CompanionTheory.SiegelND.Coef GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SiegelND.Coef.Lim
theorem _root_.solution (σ : E →ₐ[F] E) (v : HeightOneSpectrum (𝓞 F)) {n : ℕ} (y : HermR (AF F) σ n) (i j : Fin n) :
    ((hermV σ v (hermFin σ y) : HermR (Fv F v) σ n) : Matrix (Fin n) (Fin n) (Fv F v ⊗[F] E)) i j =
      Algebra.TensorProduct.map ((evalV F v).comp (sndA F)) (AlgHom.id F E)
        ((y : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) i j) := by
  have h : Algebra.TensorProduct.map ((evalV F v).comp (sndA F)) (AlgHom.id F E) =
      (Algebra.TensorProduct.map (evalV F v) (AlgHom.id F E)).comp
        (Algebra.TensorProduct.map (sndA F) (AlgHom.id F E)) := by
    rw [← Algebra.TensorProduct.map_comp]
    rfl
  rw [h]
  rfl
end GlobalTheory.CompanionTheory.SiegelND.Coef.Lim

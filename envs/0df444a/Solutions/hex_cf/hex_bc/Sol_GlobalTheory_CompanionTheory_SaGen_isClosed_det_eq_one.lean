-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SaGen.isClosed_det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:03:09.131291+00:00
-- url     : https://prove2.me/submissions/2b607537-535e-46ef-8b1e-9287d493c06c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_92.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetOneUnitaryClosed
import Theorems.hex_77.hex_70.Thm_GlobalTheory_CompanionTheory_SW_TopK_isTopRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen
namespace GlobalTheory.CompanionTheory.SaGen
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ {M : ℕ} (J : Matrix (Fin M) (Fin M) E) {K : Type} [NontriviallyNormedField K] [Algebra F K], IsClosed {x : HA K σ J | ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)).det = 1} := by
  intro F E _ _ _ _ _ σ _ M J K _ _
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI : IsTopologicalRing (K ⊗[F] E) := GlobalTheory.CompanionTheory.SW.TopK.isTopRing K
  haveI : T2Space (K ⊗[F] E) :=
    (GlobalTheory.CompanionTheory.SW.TopK.coordHomeo K (Module.finBasis F E)).isEmbedding.t2Space
  have hc : Continuous fun x : HA K σ J =>
      ((HA.mat K σ J x).1 : Matrix (Fin M) (Fin M) (K ⊗[F] E)) :=
    Units.continuous_val.comp continuous_subtype_val
  exact isClosed_eq hc.matrix_det continuous_const
end GlobalTheory.CompanionTheory.SaGen

-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.WittDiag.trans_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:36:33.018484+00:00
-- url     : https://prove2.me/submissions/0fde31a9-807f-4821-a21a-52dd6c98ba73

import Mathlib
import Definitions.hex_4a.hex_60.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_InclRAlgebraMap
import Definitions.hex_87.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicUnitaryOrbits_StLamOf
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_91.hex_f4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsNormOneUnitShift
import Definitions.hex_da.hex_21.Def_CompanionTheory_AutomorphicTheory_ThetaDilations_HfSubSmul
import Definitions.hex_89.hex_e8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionDiagonalGramTuples
import Theorems.hex_71.hex_18.Thm_CompanionTheory_PlacePermOperatorBicommutantSpan_witt_diag
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_62.hex_f7.Thm_GlobalTheory_CompanionTheory_SW_LamUnit_exists_norm_one_sub_isUnit
import Theorems.hex_87.hex_9b.Thm_GlobalTheory_GaussMean_OneVec_sigR_sigR
import Theorems.hex_7e.hex_70.Thm_P2M_CompanionTheory_PlacePermOperatorBicommutantSpan_cT_JR__09b37f4616b7


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.WittDiag
namespace GlobalTheory.CompanionTheory.SW.WittDiag
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (R : Type) [CommRing R] [Algebra F R], PIW.AdelicOrbitU.UnitChoice R → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ) (D : Fin n → Rˣ) (X Y : Fin n → Fin M → R ⊗[F] E), gramR R σ J X = Matrix.diagonal (fun i => algebraMap R (R ⊗[F] E) (D i : R)) → gramR R σ J Y = gramR R σ J X → ∃ h : HA R σ J, actW R σ J h X = Y := by
  intro F E _ _ _ _ _ σ hcm R _ _ hU M J hJ n D X Y hX hY
  obtain ⟨g, hg, e⟩ := CompanionTheory.PlacePermOperatorBicommutantSpan.witt_diag (GlobalTheory.GaussMean.OneVec.sigR_sigR R hcm) (CompanionTheory.PlacePermOperatorBicommutantSpan.cT_JR' R hJ) _
    (fun i => (D i).isUnit.map _)
    (fun i t => LamUnit.exists_norm_one_sub_isUnit F E σ hcm R hU t (D i)) X Y
    (fun a b => congrFun (congrFun hX a) b)
    fun a b => congrFun (congrFun (hY.trans hX) a) b
  exact ⟨⟨g, hg⟩, funext e⟩
end GlobalTheory.CompanionTheory.SW.WittDiag

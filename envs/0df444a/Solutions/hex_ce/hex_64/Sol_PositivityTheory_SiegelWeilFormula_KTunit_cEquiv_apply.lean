-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KTunit.cEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:14:03.004789+00:00
-- url     : https://prove2.me/submissions/81dc3b30-7eff-402c-8668-85cc01c24fb4

import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairLatticeTheta
import Definitions.hex_98.hex_ca.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnitaryChartEquiv_CEquivApply
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KTunit
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory.SiegelWeilFormula.TBij.Adp
attribute [local instance high] PositivityTheory.SiegelWeilFormula.KTunit.measTup
attribute [local instance] PositivityTheory.SiegelWeilFormula.KTunit.borelTup
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.KTunit
theorem _root_.solution (d : SD σ) {κ : Type} (τ : κ ≃ Ix d) (X : Mx F E d.m d.n) : cEquiv d τ X = cmap d τ X := rfl
end PositivityTheory.SiegelWeilFormula.KTunit

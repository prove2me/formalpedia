-- Prove2me | solution 1 for GlobalTheory.PoinDer.termDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T02:15:05.686907+00:00
-- url     : https://prove2.me/submissions/7619b03a-4434-455e-9f30-2895be3ce3fe

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesIsAutomorphicStatement
import Definitions.hex_ea.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemSmoothFunctionsOfClosedRightDerivatives
import Definitions.hex_a5.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCommonLevelGrowthExponentGKMap
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_0a.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormLevelIndicatorCoefficientTestLeDecayStatement
import Definitions.hex_62.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoefficientPoincareSeriesSummableMajorantStatement
import Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtLevelIndicatorCoefficientTestOneParamStatement
import Definitions.hex_77.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DecayWeightOneParamTranslateLeConstMulStatement
import Definitions.hex_a2.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesSmoothModerateGrowthDeriv
import Theorems.hex_6d.hex_3a.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_coef
import Theorems.hex_3d.hex_98.Thm_GlobalTheory_T_hasDerivAt_levelIndicatorCoefficientTest_oneParam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Classical
noncomputable section
open GlobalTheory GlobalTheory.PoinDer
variable {D : D7}
namespace GlobalTheory.PoinDer
theorem _root_.solution (hHC : GlobalTheory.Published.HarishChandraModules) (θ : InfFam D) (hθ : IsInfFam θ) {V : HSp D}
    {S : D.what₂.Tau → SPar} (M : DSModel V S) (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (v b : ∀ τ, M.H τ)
    (τ : D.what₂.Tau) (hb : b τ ∈ GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension.kFin M τ) {X : Matrix (Fin V.rank) (Fin V.rank) ℂ} (hX : X ∈ lieAt V τ)
    (x : GA D V) :
    HasDerivAt (fun s : ℝ => coef θ M K v b (x * oneP θ V τ X s))
      (coef θ M K v (Function.update b τ (dRep (M.rep τ) X (b τ))) x) 0 :=
  GlobalTheory.T.hasDerivAt_levelIndicatorCoefficientTest_oneParam D hHC θ hθ V S M K v b τ hb X hX x
end GlobalTheory.PoinDer

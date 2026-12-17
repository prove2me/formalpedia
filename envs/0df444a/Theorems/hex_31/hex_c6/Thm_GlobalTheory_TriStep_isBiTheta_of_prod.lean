-- Prove2me | Theorems.hex_31.hex_c6.Thm_GlobalTheory_TriStep_isBiTheta_of_prod
-- name    : GlobalTheory.TriStep.isBiTheta_of_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:03:36.08018+00:00
-- url     : https://prove2.me/theorems/31c6dc63-0591-5f25-9e30-32c3f955324c
-- title:
--   Tri Step: is Bi Theta of prod
-- statement:
--   The Tri Step construction uses the is Bi Theta of prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDoubleStepTrilinearFormProperties.lean#L68-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitPlaceDoubleStepTrilinearFormProperties.lean#L68-L86

import Mathlib
import Definitions.hex_d8.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemTranslate
import Definitions.hex_00.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapBesselToFourierJacobiLocalModelStatement
import Definitions.hex_a1.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapFourierJacobiToBesselLocalModelStatement
import Definitions.hex_f2.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineContractionSplitPlaceLocalModelStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilDatumLocalModelFormulaStatement
import Definitions.hex_23.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlacesStatement
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatThetaMapsConvergeThetaFunctionsStatement
import Definitions.hex_1f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergInvariantFactorsContraction
import Definitions.hex_6f.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SliceColMem
import Definitions.hex_cd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftValueBilinearStatement
import Definitions.hex_e3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSpaceOfTypedAutomorphicStatement
import Definitions.hex_5f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleLiftValueEquivariantSymmetricUnipotentStatement
import Definitions.hex_54.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalBimodelTranslationStatement
import Definitions.hex_5c.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleThetaLiftValueInvariantMiddleGLStatement
import Definitions.hex_c5.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepValueEqTrilinearTensorValueStatement
import Definitions.hex_23.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AconvSingleList
import Definitions.hex_22.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsJointlySmoothBiThetaTwoVarCombinationStatement
import Definitions.hex_de.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselThetaContractionExtendByZeroVacuumSmoothStatement
import Definitions.hex_13.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTopStatement
import Definitions.hex_06.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontriviaStatement
import Definitions.hex_7d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousKappa
import Definitions.hex_a1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceDoubleStepTrilinearFormProperties
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TriStep

theorem GlobalTheory.TriStep.isBiTheta_of_prod {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {A S A' : HSp D} {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] (Λ : SB (X × Y) →ₗ[ℂ] (WO A S → WO S A' → ℂ))
    (h : ∀ a b, IsBiTheta ψ A S A' (Λ (GlobalTheory.LocFlat.CFac.prodSB a b))) (Ξ : SB (X × Y)) : IsBiTheta ψ A S A' (Λ Ξ) := by sorry

-- Prove2me | solution 1 for GlobalTheory.RowReal.compAt_vtxPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:45:48.994481+00:00
-- url     : https://prove2.me/submissions/af4756cb-56c8-44c1-a282-81033cedc888

import Mathlib
import Definitions.hex_71.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowSizesNR
import Definitions.hex_ee.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOnAtTau
import Definitions.hex_da.hex_37.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AtPlaceIffEqAtTau
import Definitions.hex_97.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPermOfCardFalse
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitVacuumStandardLatticesDefinitePair
import Definitions.hex_6f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefNodeIsV
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_3f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RealMeasureUniformInTupleOfThetaLiftScalar
import Definitions.hex_d5.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsRealFnNeZero
import Definitions.hex_b5.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MeasurePreservingMulRight
import Theorems.hex_b2.hex_37.Thm_GlobalTheory_RowReal_compAt_realAll
import Theorems.hex_2e.hex_80.Thm_GlobalTheory_RowReal_vtxPt_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowReal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowReal
theorem _root_.solution {W : G.Weil} {X : Node} (hX : PosOnb W X) (u : UG D.what₂.Tau (G.V X).rank) (τ : D.what₂.Tau) :
    compAt W.θ τ (mt (G.V X) (vtxPt W X u)) =
      W.onb X τ * (u τ : Matrix (Fin (G.V X).rank) (Fin (G.V X).rank) ℂ) * (W.onb X τ)⁻¹ := by
  rw [vtxPt_eq hX]
  exact compAt_realAll W.θ_is (onbConj_mem hX u) τ
end GlobalTheory.RowReal

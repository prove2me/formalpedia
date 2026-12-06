-- Prove2me | Theorems.hex_43.hex_d6.Thm_GlobalTheory_RowReal_compAt_kappa_snd
-- name    : GlobalTheory.RowReal.compAt_kappa_snd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:41:21.167639+00:00
-- url     : https://prove2.me/theorems/43d607af-6183-5cdf-a28d-24c056b64c81
-- title:
--   Row Real: comp At kappa snd
-- statement:
--   The Row Real construction uses the comp At kappa snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingMulRight.lean#L321-L326
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MeasurePreservingMulRight.lean#L321-L326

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
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix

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

theorem GlobalTheory.RowReal.compAt_kappa_snd {W : G.Weil} (g : Gc D.what₂.Tau (rowSizes D)) (i : Fin (D.R.m + 1))
    (hW : PosOnb W (.grid i D.R.m)) (τ : D.what₂.Tau) : compAt W.θ τ (mt (G.V (.grid i D.R.m)) ((kappa W g).2 i)) =
      W.onb (.grid i D.R.m) τ * ((g.2 i τ : Matrix.unitaryGroup _ ℂ) : Matrix _ _ ℂ).submatrix
        (Fin.cast (rank_gridM G (i := i) (Nat.lt_succ_iff.1 i.2)))
        (Fin.cast (rank_gridM G (i := i) (Nat.lt_succ_iff.1 i.2))) * (W.onb (.grid i D.R.m) τ)⁻¹ := by sorry

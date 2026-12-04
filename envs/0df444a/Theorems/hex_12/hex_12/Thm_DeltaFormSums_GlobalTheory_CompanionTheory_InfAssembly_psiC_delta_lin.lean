-- Prove2me | Theorems.hex_12.hex_12.Thm_DeltaFormSums_GlobalTheory_CompanionTheory_InfAssembly_psiC_delta_lin
-- name    : DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.psiC_delta_lin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:40:45.064611+00:00
-- url     : https://prove2.me/theorems/12120705-cdd9-5aeb-8c2f-4390d757f54f
-- title:
--   Inf Assembly: psi C delta lin
-- statement:
--   The Inf Assembly construction uses the psi C delta lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L83-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchimedeanSumSizeBoundLargeDataFromFactors.lean#L83-L91

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_16.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnitaryConjSplitSupportedFiniteAdelicPoi
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_20.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorBoundAtEmbeddingOfComplexOpNormSq
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanSumSizeBoundLargeDataFromFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DeltaFormSums
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
noncomputable section
open DeltaFormSums.GlobalTheory DeltaFormSums.GlobalTheory.CompanionTheory DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.UG

theorem DeltaFormSums.GlobalTheory.CompanionTheory.InfAssembly.psiC_delta_lin {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (rp : ClassReps G) (cl : G.ClPlus)
    (x : FinPt G (.top 0)) (hx : gamOrd (Xp G) G.Kplus x ≠ 0) {ι : Type} [Fintype ι] (w : ι → D.what₂.LL) (b : ι → WtSp G) :
    psiC (rp.delta cl (∑ i, w i • b i)) x = ∑ i, D.what₂.embLL (w i) • psiC (rp.delta cl (b i)) x := by sorry

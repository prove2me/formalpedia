-- Prove2me | Theorems.hex_09.hex_65.Thm_GlobalTheory_T_heckeInnerProductFormula_of_doublingEuler
-- name    : GlobalTheory.T.heckeInnerProductFormula_of_doublingEuler
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:39:06.013155+00:00
-- url     : https://prove2.me/theorems/09653786-d10d-5684-88b1-0bf635feae0e
-- title:
--   T: hecke Inner Product Formula of doubling Euler
-- statement:
--   The T construction uses the hecke Inner Product Formula of doubling Euler property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeInnerProductFormulaOfDoublingEulerStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeckeInnerProductFormulaOfDoublingEulerStatement.lean#L14-L15

import Mathlib
import Definitions.hex_35.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeInnerProductFormulaOfDoublingEuler
import Definitions.hex_1b.hex_df.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IntegrandSZero
import Definitions.hex_83.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeckeInnerProductFormulaOfDoublingEulerStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec ThetaClause SectionClause CoefClause)
open GlobalTheory.Mem.Th (CptF)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.heckeInnerProductFormula_of_doublingEuler : ∀ D : D7, GlobalForm D → EulerRight D → HeckeForm D := by sorry

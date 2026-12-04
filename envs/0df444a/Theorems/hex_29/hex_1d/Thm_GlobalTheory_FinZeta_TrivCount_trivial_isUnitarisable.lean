-- Prove2me | Theorems.hex_29.hex_1d.Thm_GlobalTheory_FinZeta_TrivCount_trivial_isUnitarisable
-- name    : GlobalTheory.FinZeta.TrivCount.trivial_isUnitarisable
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T18:08:37.78233+00:00
-- url     : https://prove2.me/theorems/291da4ea-1497-5486-b4a5-17141b00a633
-- title:
--   Triv Count: trivial is Unitarisable
-- statement:
--   The Triv Count construction uses the trivial is Unitarisable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumCardCosetsDiagonalDoubleCosetGL.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasSumCardCosetsDiagonalDoubleCosetGL.lean#L16-L23

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_26.hex_48.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParamTrivialBoundUnitaryGLStatement
import Definitions.hex_bc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumHeckeEigenvalueGeneratingSeriesGLStatement
import Definitions.hex_37.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasSumCardCosetsDiagonalDoubleCosetGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.LFun GlobalTheory.AdelicU GlobalTheory.PRep GlobalTheory.FinZeta GlobalTheory.AdelicScalar GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.LiftRows
open Formalism.IndefR.Lev (levG levChi IsBaseFrame)
open Formalism.UG (IsUnifV qV IsUnramInv GU KU IsInertAt Hecke dosetInd IsCommensurated)
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (IsUnitarisable IsIrrSmooth bcParam)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FinZeta GlobalTheory.FinZeta.TrivCount

theorem GlobalTheory.FinZeta.TrivCount.trivial_isUnitarisable {G : Type} [Group G] :
    IsUnitarisable (Representation.trivial ℂ G ℂ) := by sorry

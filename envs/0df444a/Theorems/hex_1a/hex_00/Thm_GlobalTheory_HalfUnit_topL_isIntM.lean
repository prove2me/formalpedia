-- Prove2me | Theorems.hex_1a.hex_00.Thm_GlobalTheory_HalfUnit_topL_isIntM
-- name    : GlobalTheory.HalfUnit.topL_isIntM
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T02:14:26.252135+00:00
-- url     : https://prove2.me/theorems/1a000417-2f8f-591e-9868-ed93e390bfc1
-- title:
--   Half Unit: top L is Int M
-- statement:
--   The Half Unit construction uses the top L is Int M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralIdempotentMulOfUnitTopBlockReductions.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IntegralIdempotentMulOfUnitTopBlockReductions.lean#L93-L98

import Mathlib
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConstMemBddAut
import Definitions.hex_46.hex_88.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntegralInverseAtSplitPlacesOfUnitsStatement
import Definitions.hex_6e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralIdempotentMulOfUnitTopBlockReductions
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
noncomputable section
open GlobalTheory GlobalTheory.HalfUnit
variable {D : D7}
local notation "SI" => Formalism.L2.Herm.intAf D.host.F D.host.E

theorem GlobalTheory.HalfUnit.topL_isIntM {m n : ℕ} {A : Matrix (Fin m) (Fin n) (EAf D)} (hA : IsIntM A) : IsIntM (topL n A) := by sorry

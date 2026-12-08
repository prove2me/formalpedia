-- Prove2me | Theorems.hex_33.hex_e6.Thm_GlobalTheory_AdjTr_dag_cj
-- name    : GlobalTheory.AdjTr.dag_cj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:23:35.488482+00:00
-- url     : https://prove2.me/theorems/33e6f3da-c0f2-5ddd-ae0e-92ffbb8e5e03
-- title:
--   Adj Tr: dag cj
-- statement:
--   The Adj Tr construction uses the dag cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealIntertwinerDownArrowTransportAdjoint.lean#L72-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RealIntertwinerDownArrowTransportAdjoint.lean#L72-L73

import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_5e.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumComplexConjugateOfNegHermitianSpaceStatement
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFockPureTensorMapNegFormSpaceEqStatement
import Definitions.hex_25.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealIntertwinerDownArrowTransportAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.ChiGrid GlobalTheory.GridJoin
open scoped Pointwise TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chain GlobalTheory.ChainFr GlobalTheory.Chain.RealIt GlobalTheory.PairLift
noncomputable section
open GlobalTheory GlobalTheory.AdjTr
variable {D : D7}

theorem GlobalTheory.AdjTr.dag_cj {S T : HSp D} (F : WO S T → ℂ) : dag S T (GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger.cj id F) = F ∘ adjO S T := by sorry

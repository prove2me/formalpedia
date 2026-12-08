-- Prove2me | Theorems.hex_07.hex_34.Thm_GlobalTheory_T_isNonzeroFockVacuum_conj_unitVacuum_negSpace
-- name    : GlobalTheory.T.isNonzeroFockVacuum_conj_unitVacuum_negSpace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:11:12.462619+00:00
-- url     : https://prove2.me/theorems/07349be7-5483-5418-860d-bd817dec0708
-- title:
--   T: is Nonzero Fock Vacuum conj unit Vacuum neg Space
-- statement:
--   The T construction uses the is Nonzero Fock Vacuum conj unit Vacuum neg Space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement.lean#L13-L14

import Mathlib
import Definitions.hex_61.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpace
import Mathlib
import Definitions.hex_24.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjRepApply
import Definitions.hex_25.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsNonzeroFockVacuumConjUnitVacuumNegSpaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isNonzeroFockVacuum_conj_unitVacuum_negSpace : ∀ {D : D7} (S T : GlobalTheory.Grid.Node D) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (f : WO S.V T.V → ℂ), GlobalTheory.Grid.IsVac ψ θ true S T f → GlobalTheory.Chain.IsVacVec ψ θ S.M T.M (GlobalTheory.IndefiniteRowSideFullHecke.ConjugateAdjointDagger.cj id f) := by sorry

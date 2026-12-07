-- Prove2me | Theorems.hex_0f.hex_6f.Thm_GlobalTheory_T_badPlacesPrimeToHost_baseTuple
-- name    : GlobalTheory.T.badPlacesPrimeToHost_baseTuple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:56:49.225571+00:00
-- url     : https://prove2.me/theorems/0f6fd84c-aeaf-5010-b28a-f0509cc15044
-- title:
--   T: bad Places Prime To Host base Tuple
-- statement:
--   The T construction uses the bad Places Prime To Host base Tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadPlacesPrimeToHostBaseTupleStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BadPlacesPrimeToHostBaseTupleStatement.lean#L10-L11

import Mathlib
import Definitions.hex_ed.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadPlacesPrimeToHostBaseTuple
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_10.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BadPlacesPrimeToHostBaseTupleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.badPlacesPrimeToHost_baseTuple : ∀ {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), GlobalTheory.Core5 R F → PrimeToHost R A.μ0 := by sorry

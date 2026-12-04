-- Prove2me | Theorems.hex_2a.hex_bd.Thm_GlobalTheory_OneFormTest_bijective_and_ratMu
-- name    : GlobalTheory.OneFormTest.bijective_and_ratMu
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:36.398663+00:00
-- url     : https://prove2.me/theorems/2abd0692-471b-5946-a634-c6358c7cc1d4
-- title:
--   One Form Test: bijective and rat Mu
-- statement:
--   The One Form Test construction uses the bijective and rat Mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L195-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemRangeToF.lean#L195-L230

import Mathlib
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_b4.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantEuclideanComplex
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_04.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemRangeToF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace Matrix
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.OneFormTest
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G]
  {Pl0 T J : Type} [Fintype J] {F : DefFam K G Pl0 T J} (X : CxData F.amb)
variable {X}

theorem GlobalTheory.OneFormTest.bijective_and_ratMu {s : ℕ} (hF : F.Ok s) (hT : FormsTie X) (hg : ThroughGood X)
    (hr : GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.RowTest X) (hon : ∀ t, Function.Surjective (X.Θ t))
    {fc : DefSub F.amb → DefFace F.base} (cr : Crd F.amb fc) (b : Bool) (hc : GlobalTheory.EquivariantEuclideanComplex.IsCoord cr b X.zs ⊥ 1) :
    (∀ t, Function.Bijective (X.iC cr b t)) ∧ X.RATmu cr b := by sorry

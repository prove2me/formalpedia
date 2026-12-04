-- Prove2me | Theorems.hex_33.hex_31.Thm_GlobalTheory_LiftScalarTest_scal_of_one
-- name    : GlobalTheory.LiftScalarTest.scal_of_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:47:04.774764+00:00
-- url     : https://prove2.me/theorems/33318627-ae9f-57cd-a014-9b8fb74a8b8c
-- title:
--   Lift Scalar Test: scal of one
-- statement:
--   The Lift Scalar Test construction uses the scal of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/CarriesOfKilled.lean#L31-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/TwistSurvey/CarriesOfKilled.lean#L31-L43

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_f8.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_TwistSurvey_CarriesOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.LiftScalarTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.LiftScalarTest.scal_of_one {M C : Type} [AddCommGroup M] [Module ℂ M] (f : M → M) (h0 : f 0 = 0) (P : C → Submodule ℂ M) (k : C → Prop)
    (h1 : ∀ c c', k c → k c' → P c = P c') (hA : ∀ c, P c ≠ ⊥ → ∃ l : ℝ, ∀ x ∈ P c, f x = (l : ℂ) • x) :
    ∃ l : ℝ, ∀ x ∈ ⨆ (c : C) (_ : k c), P c, f x = (l : ℂ) • x := by sorry

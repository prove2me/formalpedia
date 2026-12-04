-- Prove2me | Theorems.hex_12.hex_24.Thm_GlobalTheory_ConjLiftCounterexample_inner_of_unitary
-- name    : GlobalTheory.ConjLiftCounterexample.inner_of_unitary
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:17:56.682298+00:00
-- url     : https://prove2.me/theorems/122464b1-4893-587b-8b12-7a86cecb882a
-- title:
--   Conj Lift Counterexample: inner of unitary
-- statement:
--   The Conj Lift Counterexample construction uses the inner of unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/PhaseBreaksTargetParts.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/RotationExamples/PhaseBreaksTargetParts.lean#L19-L25

import Mathlib
import Definitions.hex_b8.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilGramSignature
import Definitions.hex_b9.hex_9c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_PhaseBreaksTargetParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature
open GlobalTheory GlobalTheory.ConjLiftCounterexample
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {i : Fin D.R.m}
  {σ : D.what₂.LL →+* ℂ}

theorem GlobalTheory.ConjLiftCounterexample.inner_of_unitary {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] (U : X ≃ₗᵢ[ℂ] X) (g : X → X)
    (hg : ∀ a b, ⟪g a, g b⟫_ℂ = ⟪a, b⟫_ℂ) {κ : ℂ} (hκ : ‖κ‖ = 1) {p p' q q' : X} (h : U p = κ • g q) (h' : U p' = κ • g q') :
    ⟪p, p'⟫_ℂ = ⟪q, q'⟫_ℂ := by sorry

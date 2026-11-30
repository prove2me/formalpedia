-- Prove2me | Theorems.hex_1e.hex_b5.Thm_GlobalTheory_LocGL_isGenericFor_mulShift_iff
-- name    : GlobalTheory.LocGL.isGenericFor_mulShift_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:02.902763+00:00
-- url     : https://prove2.me/theorems/1eb5fde8-51f3-4573-8a83-ce67f2b80a5c
-- title:
--   Loc GL: is Generic For mul Shift iff
-- statement:
--   The Loc GL construction uses the is Generic For mul Shift iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L205-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L205-L210

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_32.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialTwJacquetOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix MeasureTheory
open scoped Topology
open GlobalTheory GlobalTheory.LocGL
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {N : ℕ}

theorem GlobalTheory.LocGL.isGenericFor_mulShift_iff {ψ : AddChar k Circle} {π : Representation ℂ (GL (Fin N) k) V} (a : kˣ) :
    IsGenericFor (ψ.mulShift (a : k)) π ↔ IsGenericFor ψ π := by sorry

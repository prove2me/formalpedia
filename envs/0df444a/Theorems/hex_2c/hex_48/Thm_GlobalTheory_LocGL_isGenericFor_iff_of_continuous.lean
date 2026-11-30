-- Prove2me | Theorems.hex_2c.hex_48.Thm_GlobalTheory_LocGL_isGenericFor_iff_of_continuous
-- name    : GlobalTheory.LocGL.isGenericFor_iff_of_continuous
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:27:15.949679+00:00
-- url     : https://prove2.me/theorems/2c48721c-3556-56ca-abfc-7327e4d75e45
-- title:
--   Loc GL: is Generic For iff of continuous
-- statement:
--   The Loc GL construction uses the is Generic For iff of continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L328-L331
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NontrivialTwJacquetOfSurjective.lean#L328-L331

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
variable [TopologicalSpace k]
variable [ValuativeRel k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LocGL.isGenericFor_iff_of_continuous {ψ ψ' : AddChar k Circle} (hψ : Continuous ψ) (h1 : ψ ≠ 1) (h' : Continuous ψ')
    (h1' : ψ' ≠ 1) (π : Representation ℂ (GL (Fin N) k) V) : IsGenericFor ψ π ↔ IsGenericFor ψ' π := by sorry

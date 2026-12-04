-- Prove2me | Theorems.hex_33.hex_8f.Thm_GlobalTheory_IsotConjFix_select
-- name    : GlobalTheory.IsotConjFix.select
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:55:17.781329+00:00
-- url     : https://prove2.me/theorems/338f13b4-0dae-5f49-a279-4ab5894bcbc4
-- title:
--   Isot Conj Fix: select
-- statement:
--   The Isot Conj Fix construction uses the select property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorIdentityIsotypicConjugateType.lean#L91-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorIdentityIsotypicConjugateType.lean#L91-L127

import Mathlib
import Definitions.hex_a0.hex_52.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SerFixOne
import Definitions.hex_c0.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteLevelAdelicSubset
import Definitions.hex_2b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorIdentityIsotypicConjugateType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.ArithmeticCylinders Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.AutomorphicEvaluation Formalism.IndefR.principalLevelFrame Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField ReciprocityTheory.Aut Formalism.AUTREP GlobalTheory.Mem.SRe GlobalTheory.LabPin
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LabPin.instCM
noncomputable section
open GlobalTheory GlobalTheory.IsotConjFix
open Formalism.IndefR.principalLevelFrame
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable {A : Type} [AddCommGroup A] [Module ℂ A]

theorem GlobalTheory.IsotConjFix.select {ρ : Formalism.AUTREP.GAf L n →* Module.End ℂ A} {J : Type} [DecidableEq J] (R : J → Submodule ℂ A)
    (hst : ∀ j h, ∀ y ∈ R j, ρ h y ∈ R j)
    (hirr : ∀ j (W : Submodule ℂ A), (∀ h, ∀ y ∈ W, ρ h y ∈ W) → R j ⊓ W = ⊥ ∨ R j ≤ W) (s : Finset J) :
    ∃ t ⊆ s, Indep R t ∧ ⨆ j ∈ t, R j = ⨆ j ∈ s, R j := by sorry

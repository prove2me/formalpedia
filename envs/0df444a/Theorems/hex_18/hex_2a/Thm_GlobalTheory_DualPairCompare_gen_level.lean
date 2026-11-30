-- Prove2me | Theorems.hex_18.hex_2a.Thm_GlobalTheory_DualPairCompare_gen_level
-- name    : GlobalTheory.DualPairCompare.gen_level
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:37:25.530767+00:00
-- url     : https://prove2.me/theorems/182a5bf7-9676-5fb9-b376-ac9685508006
-- title:
--   Dual Pair Compare: gen level
-- statement:
--   The Dual Pair Compare construction uses the gen level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L54-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ContinuousOfIsTheta.lean#L54-L64

import Mathlib
import Definitions.hex_4e.hex_74.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CoordDnApply
import Definitions.hex_4b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ContinuousOfIsTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke
variable {M N : Type} [AddCommGroup M] [TopologicalSpace M] [AddCommGroup N] [TopologicalSpace N]

theorem GlobalTheory.DualPairCompare.gen_level (φ : M ≃+ N) (h1 : Continuous φ) (h2 : Continuous φ.symm) (Z Q : M → Prop) (Z' Q' : N → Prop)
    (hZ : ∀ x, Z' (φ x) ↔ Z x) (hQ : ∀ x, Q' (φ x) ↔ Q x) :
    (∃ U : AddSubgroup N, IsOpen (U : Set N) ∧ ∀ u ∈ U, Z' u → Q' u) ↔
      ∃ U : AddSubgroup M, IsOpen (U : Set M) ∧ ∀ u ∈ U, Z u → Q u := by sorry

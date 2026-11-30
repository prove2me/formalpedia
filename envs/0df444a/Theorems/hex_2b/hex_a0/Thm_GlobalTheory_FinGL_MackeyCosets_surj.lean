-- Prove2me | Theorems.hex_2b.hex_a0.Thm_GlobalTheory_FinGL_MackeyCosets_surj
-- name    : GlobalTheory.FinGL.MackeyCosets.surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:13:50.135302+00:00
-- url     : https://prove2.me/theorems/2ba0597e-638e-5492-8a7b-08b89aee2df9
-- title:
--   Mackey Cosets: surj
-- statement:
--   The Mackey Cosets construction uses the surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenCoindMackeyDoubleCosets.lean#L58-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenCoindMackeyDoubleCosets.lean#L58-L112

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_09.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.MackeyCosets
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {G : Type} [Group G] {P U : Subgroup G} {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Representation ℂ P V) (χ : G → ℂ)

theorem GlobalTheory.FinGL.MackeyCosets.surj (h1 : χ 1 = 1) (hχ : ∀ u ∈ U, ∀ u' ∈ U, χ (u * u') = χ u * χ u') {ι : Type} (x : ι → G)
    (hx : ∀ i i' : ι, ∀ p ∈ P, ∀ u ∈ U, p * x i = x i' * u → i = i') :
    Function.Surjective (evalMap (U := U) σ χ x) := by sorry

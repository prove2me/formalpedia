-- Prove2me | Theorems.hex_29.hex_f8.Thm_GlobalTheory_OrbitTerm_detNorm_eq_one_of_mem_autGL
-- name    : GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:32:10.402298+00:00
-- url     : https://prove2.me/theorems/29f8433b-f55b-53d0-a7dc-5188f8500dda
-- title:
--   Orbit Term: det Norm eq one of mem aut GL
-- statement:
--   The Orbit Term construction uses the det Norm eq one of mem aut GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetNormSqEqOneOfMemLatticeAut.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DetNormSqEqOneOfMemLatticeAut.lean#L13-L27

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DetNormSqEqOneOfMemLatticeAut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
open GlobalTheory GlobalTheory.OrbitTerm
open MeasureTheory NumberField Matrix Finset
open MeasureTheory NumberField Matrix Finset

theorem GlobalTheory.OrbitTerm.detNorm_eq_one_of_mem_autGL : ∀ (E : Type) [Field E] [NumberField E],
    IsTotallyComplex E → ∀ (j : ℕ) (Λ : Submodule (𝓞 E) (Fin j → E)), Submodule.IsLattice E Λ →
      ∀ γ ∈ _root_.GlobalTheory.FlagMeas.autGL E j Λ, _root_.GlobalTheory.FlagMeas.detNorm E j γ = 1 := by sorry

-- Prove2me | Theorems.hex_02.hex_30.Thm_GlobalTheory_AutMult_Model_multTensor_one
-- name    : GlobalTheory.AutMult.Model.multTensor_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T15:59:20.747063+00:00
-- url     : https://prove2.me/theorems/0230e264-3dbe-5e92-bcbb-ad83da2093ed
-- title:
--   Model: mult Tensor one
-- statement:
--   The Model construction uses the mult Tensor one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L99-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/MemL2AutomorphicCharacter.lean#L99-L118

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model

theorem GlobalTheory.AutMult.Model.multTensor_one {G G₁ G₂ K : Type} [Group G] [Group G₁] [Group G₂] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (j₁ : G₁ →* G) (j₂ : G₂ →* G) (hj : ∀ g, ∃ a b, j₂ a * j₁ b = g) (ρ : G →* (K →L[ℂ] K)) (U : Submodule ℂ K) :
    multTensor j₁ j₂ (Representation.trivial ℂ G₁ ℂ) (charRep 1) ρ U = multIn (charRep 1) ρ U := by sorry

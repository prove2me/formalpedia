-- Prove2me | Theorems.hex_11.hex_6c.Thm_GlobalTheory_HomCovolume_exists_coords
-- name    : GlobalTheory.HomCovolume.exists_coords
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:53.751848+00:00
-- url     : https://prove2.me/theorems/116c33d3-6920-459c-9634-53a9b5e366bf
-- title:
--   Hom Covolume: exists coords
-- statement:
--   The Hom Covolume construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L461-L479
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurePreservingOfBall.lean#L461-L479

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_ec.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSmulMemOfMemSpanFraction
import Definitions.hex_61.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingOfBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HomCovolume
attribute [local instance] haar_two
attribute [local instance] haar_three
variable (E : Type) [Field E] [NumberField E]

theorem GlobalTheory.HomCovolume.exists_coords {j : ℕ} (Λ : Submodule (𝓞 E) (Fin j → E)) (hΛ : Submodule.IsLattice E Λ) :
    ∃ (P : Matrix (Fin j) (Fin j) E) (c : Fin j → FractionalIdeal (𝓞 E)⁰ E), P.det ≠ 0 ∧ (∀ i, c i ≠ 0) ∧
      ∀ y, y ∈ Λ ↔ ∀ i, (P *ᵥ y) i ∈ c i := by sorry

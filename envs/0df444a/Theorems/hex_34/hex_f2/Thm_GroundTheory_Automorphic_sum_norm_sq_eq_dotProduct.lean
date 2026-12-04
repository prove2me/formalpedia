-- Prove2me | Theorems.hex_34.hex_f2.Thm_GroundTheory_Automorphic_sum_norm_sq_eq_dotProduct
-- name    : GroundTheory.Automorphic.sum_norm_sq_eq_dotProduct
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:30:36.040555+00:00
-- url     : https://prove2.me/theorems/34f2ae93-b684-5385-aec2-65a1e1950904
-- title:
--   Automorphic: sum norm sq eq dot Product
-- statement:
--   The Automorphic construction uses the sum norm sq eq dot Product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L73-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/L2LocalComponents/ArchBump.lean#L73-L77

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
variable {n : ℕ}

theorem GroundTheory.Automorphic.sum_norm_sq_eq_dotProduct {𝕜 : Type*} [RCLike 𝕜] (y : Fin n → 𝕜) :
    ((∑ i, ‖y i‖ ^ 2 : ℝ) : 𝕜) = y ⬝ᵥ star y := by sorry

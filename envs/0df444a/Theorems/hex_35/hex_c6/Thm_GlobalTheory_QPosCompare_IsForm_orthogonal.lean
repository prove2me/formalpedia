-- Prove2me | Theorems.hex_35.hex_c6.Thm_GlobalTheory_QPosCompare_IsForm_orthogonal
-- name    : GlobalTheory.QPosCompare.IsForm.orthogonal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:20:34.22048+00:00
-- url     : https://prove2.me/theorems/35c6aff9-4b2e-5599-ad94-bc4abf433a1e
-- title:
--   Is Form: orthogonal
-- statement:
--   The Is Form construction uses the orthogonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalZeroIffRationalSubspace.lean#L85-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RationalZeroIffRationalSubspace.lean#L85-L127

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_a9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PositiveRowsTuple
import Definitions.hex_a6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClassPresExtMemExtBijIsom
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalZeroIffRationalSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module
open GlobalTheory GlobalTheory.QPosCompare
variable {K X E : Type} [Field K] [AddCommGroup X] [Module K X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {σ : K →+* ℂ} (j : X →ₛₗ[σ] E)
variable {j}

theorem GlobalTheory.QPosCompare.IsForm.orthogonal [FiniteDimensional ℂ E] (h : IsForm j) {W : Submodule ℂ E} (hW : IsRatSub j W) :
    IsRatSub j Wᗮ := by sorry

-- Prove2me | Theorems.hex_04.hex_41.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_sum
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nv_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:39:35.912825+00:00
-- url     : https://prove2.me/theorems/04413002-4c3c-5019-90a5-4f6dd9de8975
-- title:
--   Pf: nv sum
-- statement:
--   The Pf construction uses the nv sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L40-L47

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.CovariantDegrees
variable {K σ : Type} [Field K]

theorem Formalism.MainNotions.ColumnSystems.Pf.nv_sum {v : σ} {ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ K} (h1 : ∀ i ∈ s, v ∉ (f i).vars) :
    v ∉ (∑ i ∈ s, f i).vars := by sorry

-- Prove2me | Theorems.hex_10.hex_61.Thm_Formalism_MainNotions_ColumnSystems_Pf_nv_mul
-- name    : Formalism.MainNotions.ColumnSystems.Pf.nv_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:39:47.745923+00:00
-- url     : https://prove2.me/theorems/10616a1a-afdf-5b43-92fd-335950d0b953
-- title:
--   Pf: nv mul
-- statement:
--   The Pf construction uses the nv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/ChainEmbInj.lean#L13-L18

import Definitions.hex_c1.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_LettersAtUpdate
import Definitions.hex_15.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_ChainEmbInj
import Theorems.hex_1a.hex_f7.Thm_Formalism_MainNotions_G_Joints_nv_mul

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

theorem Formalism.MainNotions.ColumnSystems.Pf.nv_mul {v : σ} {F G : MvPolynomial σ K} (h1 : v ∉ F.vars) (h2 : v ∉ G.vars) : v ∉ (F * G).vars := by sorry

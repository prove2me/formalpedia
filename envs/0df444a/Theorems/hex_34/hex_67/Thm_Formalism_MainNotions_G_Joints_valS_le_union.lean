-- Prove2me | Theorems.hex_34.hex_67.Thm_Formalism_MainNotions_G_Joints_valS_le_union
-- name    : Formalism.MainNotions.G.Joints.valS_le_union
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:33:19.430734+00:00
-- url     : https://prove2.me/theorems/34676185-a5f6-5b20-a86e-f61e017151b8
-- title:
--   Joints: val S le union
-- statement:
--   The Joints construction uses the val S le union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1021-L1054
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1021-L1054

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints

theorem Formalism.MainNotions.G.Joints.valS_le_union {R : Type*} [CommRing R] {ι : Type*} {n : ℕ} [NeZero n] (LL : Letters ι) (S V : Set ι)
    (hV : ∀ i ∈ V, LL.vec i = true) (F : MvPolynomial (ι × Fin n) R) :
    valS LL S F ≤ valS LL (S ∪ V) F := by sorry

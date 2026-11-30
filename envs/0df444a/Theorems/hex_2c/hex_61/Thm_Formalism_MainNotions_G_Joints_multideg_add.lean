-- Prove2me | Theorems.hex_2c.hex_61.Thm_Formalism_MainNotions_G_Joints_multideg_add
-- name    : Formalism.MainNotions.G.Joints.multideg_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T07:05:30.405449+00:00
-- url     : https://prove2.me/theorems/2c616400-e654-4069-817a-4937b08e394c
-- title:
--   Joints: multideg add
-- statement:
--   The Joints construction uses the multideg add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1332-L1333
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1332-L1333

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
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}

theorem Formalism.MainNotions.G.Joints.multideg_add (x y : ι × Fin r →₀ ℕ) (i : ι) : multideg (x + y) i = multideg x i + multideg y i := by sorry

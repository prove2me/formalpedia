-- Prove2me | Theorems.hex_45.hex_92.Thm_Formalism_MainNotions_G_GLWeightTheory_frame_matrix_mul_inverse
-- name    : Formalism.MainNotions.G.GLWeightTheory.frame_matrix_mul_inverse
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:35:56.07865+00:00
-- url     : https://prove2.me/theorems/459233f2-7e97-58ee-9a33-f877debd3d0e
-- title:
--   GLWeight Theory: frame matrix mul inverse
-- statement:
--   The GLWeight Theory construction uses the frame matrix mul inverse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/FrameChangePreservesMultidegree.lean#L22-L37

import Definitions.hex_6b.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EBeta
import Definitions.hex_26.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FrameChangePreservesMultidegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.frame_matrix_mul_inverse {k : Type} [CommRing k] {r : ℕ} [NeZero r] (cc : Fin r → k) (u : k)
    (hu : cc (lastIdx r) * u = 1) : embed_GL2_standard_swap cc * frameMatrixInverse cc u = 1 := by sorry

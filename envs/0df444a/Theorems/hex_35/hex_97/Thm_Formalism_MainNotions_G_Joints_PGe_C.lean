-- Prove2me | Theorems.hex_35.hex_97.Thm_Formalism_MainNotions_G_Joints_PGe_C
-- name    : Formalism.MainNotions.G.Joints.PGe_C
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:05:06.703082+00:00
-- url     : https://prove2.me/theorems/359754e5-8f2f-4776-b47b-cf68e0bdfb7a
-- title:
--   Joints: PGe C
-- statement:
--   The Joints construction uses the PGe C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L908-L912
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L908-L912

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
variable {B : Type*} [CommRing B]
variable {σ : Type*}

theorem Formalism.MainNotions.G.Joints.PGe_C {k : ℤ} {a : LaurentPolynomial B} (h : LGe k a) :
    PGe k (C a : MvPolynomial σ (LaurentPolynomial B)) := by sorry

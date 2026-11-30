-- Prove2me | Theorems.hex_1e.hex_0b.Thm_Formalism_MainNotions_G_Joints_LGe_mono
-- name    : Formalism.MainNotions.G.Joints.LGe_mono
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:47:56.977623+00:00
-- url     : https://prove2.me/theorems/1e0b6cce-9d21-432d-b8b0-9ff7f4af73a9
-- title:
--   Joints: LGe mono
-- statement:
--   The Joints construction uses the LGe mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L877-L878
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L877-L878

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

theorem Formalism.MainNotions.G.Joints.LGe_mono {j k : ℤ} {f : LaurentPolynomial B} (h : j ≤ k) (hf : LGe k f) : LGe j f := by sorry

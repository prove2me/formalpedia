-- Prove2me | Theorems.hex_1d.hex_a0.Thm_Formalism_MainNotions_G_Joints_HomD_X_mul
-- name    : Formalism.MainNotions.G.Joints.HomD.X_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T12:32:48.859441+00:00
-- url     : https://prove2.me/theorems/1da058ab-9786-50b3-b289-4f634e1e4dcc
-- title:
--   Hom D: X mul
-- statement:
--   The Hom D construction uses the X mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L606-L612
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L606-L612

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
variable {R : Type*} [CommRing R] {N n : ℕ} {de : Fin N → ℕ} {F G : MvPolynomial (Fin N × Fin n) R}

theorem Formalism.MainNotions.G.Joints.HomD.X_mul (j0 : Fin N) (a : Fin n) (hF : HomD de F) :
    HomD (fun i => (if i = j0 then 1 else 0) + de i) (X (j0, a) * F) := by sorry

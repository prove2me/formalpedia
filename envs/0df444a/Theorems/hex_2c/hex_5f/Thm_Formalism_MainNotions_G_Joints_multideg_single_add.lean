-- Prove2me | Theorems.hex_2c.hex_5f.Thm_Formalism_MainNotions_G_Joints_multideg_single_add
-- name    : Formalism.MainNotions.G.Joints.multideg_single_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:45:31.199223+00:00
-- url     : https://prove2.me/theorems/2c5f9172-e89a-5fbc-b61f-fd169a0f624e
-- title:
--   Joints: multideg single add
-- statement:
--   The Joints construction uses the multideg single add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L596-L604
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L596-L604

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

theorem Formalism.MainNotions.G.Joints.multideg_single_add (j0 : Fin N) (a : Fin n) (m' : Fin N × Fin n →₀ ℕ) (i : Fin N) :
    multideg (Finsupp.single (j0, a) 1 + m') i = (if i = j0 then 1 else 0) + multideg m' i := by sorry

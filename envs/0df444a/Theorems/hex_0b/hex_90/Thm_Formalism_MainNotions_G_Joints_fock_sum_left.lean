-- Prove2me | Theorems.hex_0b.hex_90.Thm_Formalism_MainNotions_G_Joints_fock_sum_left
-- name    : Formalism.MainNotions.G.Joints.fock_sum_left
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:50:53.453736+00:00
-- url     : https://prove2.me/theorems/0b90f40d-43cb-494a-bae3-79cd450e657e
-- title:
--   Joints: fock sum left
-- statement:
--   The Joints construction uses the fock sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1483-L1487
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1483-L1487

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
variable {K : Type*} [Field K] {σ : Type*}

theorem Formalism.MainNotions.G.Joints.fock_sum_left {J : Type*} (s : Finset J) (F : J → MvPolynomial σ K) (G : MvPolynomial σ K) :
    fock (∑ j ∈ s, F j) G = ∑ j ∈ s, fock (F j) G := by sorry

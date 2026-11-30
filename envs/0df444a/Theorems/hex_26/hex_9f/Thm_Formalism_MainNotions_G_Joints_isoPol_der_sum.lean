-- Prove2me | Theorems.hex_26.hex_9f.Thm_Formalism_MainNotions_G_Joints_isoPol_der_sum
-- name    : Formalism.MainNotions.G.Joints.isoPol_der_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:44:49.557753+00:00
-- url     : https://prove2.me/theorems/269f286c-0587-5ddf-a946-01d2d4424440
-- title:
--   Joints: iso Pol der sum
-- statement:
--   The Joints construction uses the iso Pol der sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2201-L2205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L2201-L2205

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
variable {K : Type} [Field K] {ι : Type} [Fintype ι] {r : ℕ}

theorem Formalism.MainNotions.G.Joints.isoPol_der_sum {A : Type} [CommRing A] [Algebra K A] {J : Type} (s : Finset J) (D : J → Derivation K A A)
    (F : A) : (∑ j ∈ s, D j) F = ∑ j ∈ s, D j F := by sorry

-- Prove2me | Theorems.hex_04.hex_df.Thm_Formalism_MainNotions_G_Joints_projection_at_of_isotypic
-- name    : Formalism.MainNotions.G.Joints.projection_at_of_isotypic
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:50:38.14005+00:00
-- url     : https://prove2.me/theorems/04df5c32-e20a-5006-bcc0-3a1de18ffcc6
-- title:
--   Joints: projection at of isotypic
-- statement:
--   The Joints construction uses the projection at of isotypic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1620-L1690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ProjectionOfIsotypicDecomposition.lean#L1620-L1690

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

theorem Formalism.MainNotions.G.Joints.projection_at_of_isotypic (D : Formalism.BasicNotions.D7) (hC : Formalism.MainNotions.CovariantDegrees.FilteredProjectorCorollaryField D) (hV : Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo D) (hdec : PolIsoDecompB)
    (p : ℕ) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (hS : Formalism.MainNotions.PlaneGramData.HidaSetting p O) : Formalism.MainNotions.PlaneGramData.FockProjectorAtRing p O := by sorry

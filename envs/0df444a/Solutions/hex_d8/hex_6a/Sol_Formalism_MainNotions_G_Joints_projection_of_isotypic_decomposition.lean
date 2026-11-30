-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.projection_of_isotypic_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:17:42.667891+00:00
-- url     : https://prove2.me/submissions/6e2f56d2-59f2-48d4-b635-ebdf2eb6ef7a

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_04.hex_df.Thm_Formalism_MainNotions_G_Joints_projection_at_of_isotypic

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
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hC : Formalism.MainNotions.CovariantDegrees.FilteredProjectorCorollaryField D) (hV : Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo D) (hdec : PolIsoDecompB) :
    Formalism.MainNotions.PlaneGramData.ArchimedeanSignatureMatching D :=
  fun p O _ _ _ _ hS => projection_at_of_isotypic D hC hV hdec p O hS
end Formalism.MainNotions.G.Joints

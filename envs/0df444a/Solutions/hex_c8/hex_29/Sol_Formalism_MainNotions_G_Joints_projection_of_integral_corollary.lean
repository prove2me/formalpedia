-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.projection_of_integral_corollary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:27:46.043564+00:00
-- url     : https://prove2.me/submissions/9220a14d-9630-4885-a0c0-924aea17e46f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_d8.hex_6a.Thm_Formalism_MainNotions_G_Joints_projection_of_isotypic_decomposition
import Theorems.hex_db.hex_bb.Thm_Formalism_MainNotions_G_Joints_polIsoDecompB_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hC : Formalism.MainNotions.CovariantDegrees.FilteredProjectorCorollaryField D) (hV : Formalism.MainNotions.CovariantDegrees.ShaLengthVersionTwo D)
    (h2 : Formalism.MainNotions.CovariantDegrees.adm2 D) : Formalism.MainNotions.PlaneGramData.ArchimedeanSignatureMatching D :=
  projection_of_isotypic_decomposition D hC hV (polIsoDecompB_of D h2)
end Formalism.MainNotions.G.Joints

-- Prove2me | solution 1 for Formalism.MainNotions.JointEigenvalueBoundsFromAnyDatum.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T21:34:51.485599+00:00
-- url     : https://prove2.me/submissions/c249c990-5549-42fa-afa0-cd7d633e93cf

import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Theorems.hex_c3.hex_87.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_theta_norm_family_of_linked
import Theorems.hex_57.hex_b4.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_theta_condition_family_of_linked
import Theorems.hex_de.hex_b2.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_stabiliser_family_of_definite
import Theorems.hex_c3.hex_94.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_injectivity_family_of_theorem
import Theorems.hex_82.hex_b7.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_family_ev_bound_of_source
import Theorems.hex_5b.hex_c5.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_familyRowsCount_of_thinScalesBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace JointEigenvalueBoundsFromAnyDatum
theorem _root_.solution {Y : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, S.TermTie (Fm.D x i)}
    (X : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), S.LocalSplitGroups.TermLocs (Fm.D x i) (Y x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ)
    (h : ThinScalesBound.OrbitValuationBound Fm) (h6 : JointEigenvalueBoundsFromAnyDatum.admF6 Fm) (h7 : JointEigenvalueBoundsFromAnyDatum.admF7 Fm) (h8 : JointEigenvalueBoundsFromAnyDatum.admF8 Fm X cN)
    (h9 : JointEigenvalueBoundsFromAnyDatum.admF9 Fm X) : JointEigenvalueBoundsFromAnyDatum.AdmF Fm X cN :=
  ⟨JointEigenvalueBoundsFromAnyDatum.theta_norm_family_of_linked Fm h, JointEigenvalueBoundsFromAnyDatum.theta_condition_family_of_linked Fm h, JointEigenvalueBoundsFromAnyDatum.stabiliser_family_of_definite Fm h, JointEigenvalueBoundsFromAnyDatum.injectivity_family_of_theorem Fm h,
    JointEigenvalueBoundsFromAnyDatum.family_ev_bound_of_source Fm h, h6, h7, h8, h9, JointEigenvalueBoundsFromAnyDatum.familyRowsCount_of_thinScalesBound Fm h⟩
end JointEigenvalueBoundsFromAnyDatum
end Formalism.MainNotions

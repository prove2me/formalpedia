-- Prove2me | solution 1 for Formalism.MainNotions.product_first_zeroth_parts.AdmF_of_pk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:47:15.40345+00:00
-- url     : https://prove2.me/submissions/5e9791fb-4c70-4b4b-b050-d33f16d6d3ca

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_6e.hex_79.Thm_Formalism_MainNotions_product_first_zeroth_parts_AdmF_of
import Theorems.hex_36.hex_cf.Thm_Formalism_MainNotions_GlobalTheoryTheory_levels_pro_g_along_family
import Theorems.hex_c4.hex_f1.Thm_Formalism_MainNotions_TaylorLogMetric_AdmF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
namespace _root_.Formalism.MainNotions.product_first_zeroth_parts
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (C22 C₄ C₅ C3 : ℝ) (h22 : TaylorLogMetric.ConclusionOnFamily Fm C22)
    (h59 : UnusedSlot33.ConclusionOnFamily Fm C₄ C₅) (h24 : StandardLattice.FamilyPartFour Fm C3)
    (hT : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ (i : Fm.Ix x) (u : (Fm.D x i).what₂.Word), IncidenceTransportConditions (Fm.D x i) u) :
    product_first_zeroth_parts.AdmF Fm :=
  product_first_zeroth_parts.AdmF_of Fm C22 C₄ C₅ h22 h59 (levels_pro_g_along_family Fm C3 h24) hT
end _root_.Formalism.MainNotions.product_first_zeroth_parts
end Formalism.MainNotions.GlobalTheoryTheory

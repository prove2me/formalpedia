-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.muDGam_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:24:54.859697+00:00
-- url     : https://prove2.me/submissions/686ef8ad-ddef-451b-b6ee-06e72a8187ca

import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Theorems.hex_c5.hex_10.Thm_Formalism_MainNotions_GlobalTheoryTheory_factDGam_of
import Theorems.hex_28.hex_1f.Thm_Formalism_MainNotions_J_muDGam_of_fact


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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ C x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, DGamMink (Fm.D x i) C) : J.MuDGam Fm := by
  obtain ⟨C, x0, h⟩ := h
  exact J.muDGam_of_fact Fm ⟨C, x0, fun x hx i => factDGam_of _ C (h x hx i)⟩
end Formalism.MainNotions.GlobalTheoryTheory

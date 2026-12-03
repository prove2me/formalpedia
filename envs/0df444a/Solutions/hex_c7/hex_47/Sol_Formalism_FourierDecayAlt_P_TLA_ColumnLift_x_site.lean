-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.ColumnLift.x_site
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:24:10.515017+00:00
-- url     : https://prove2.me/submissions/0f8bef38-3fa2-479f-8b55-21d3b6ef357d

import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_36.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LetterLiftOfParts
import Theorems.hex_e4.hex_26.Thm_Formalism_FourierDecayAlt_P_TLA_ColumnLift_gi_site
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.ColumnLift
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.TLA.L1
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.ColumnLift
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : AHyp L st) (Y : ℂ) : ∀ y ∈ siteOps L, Commute (st.x Y) y := by
  intro y hy
  have h1 : Commute (L.GG * st.x Y) y := by
    have := h.qq_site Y 1 1 y hy
    rwa [h.start.tau Y] at this
  have h3 : L.GGi * (L.GG * st.x Y) = st.x Y := by rw [← mul_assoc, L.GGi_GG, one_mul]
  rw [← h3]
  exact (gi_site L y hy).mul_left h1
end Formalism.FourierDecayAlt.P.TLA.ColumnLift

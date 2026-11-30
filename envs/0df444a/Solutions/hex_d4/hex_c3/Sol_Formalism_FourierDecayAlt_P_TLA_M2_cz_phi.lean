-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.cz_phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:10:27.650594+00:00
-- url     : https://prove2.me/submissions/c53bf529-adbe-4332-93d8-b079c83f5486

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_70.hex_d8.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_zfns
import Theorems.hex_ca.hex_1c.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] {r : ℕ} {S : Type} [Fintype S]
  [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : IsLevelStart L st) : Cz st (L.ζ * L.ζbi * L.GGi) := by
  have m1 : L.ζ ∈ zfns L := by unfold zfns; simp
  have m2 : L.ζbi ∈ zfns L := by unfold zfns; simp
  have m3 : L.GGi ∈ zfns L := by unfold zfns; simp
  exact cz_mul (cz_mul (cz_zfns h m1) (cz_zfns h m2)) (cz_zfns h m3)
end Formalism.FourierDecayAlt.P.TLA.M2

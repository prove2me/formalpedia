-- Prove2me | solution 1 for Formalism.MainNotions.J.family_rank_eq_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:28:46.264851+00:00
-- url     : https://prove2.me/submissions/ee51d528-0a36-43d1-9015-cb48b124791d

import Definitions.hex_49.hex_e4.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVa
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
import Definitions.hex_66.hex_69.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_NandDIVb
import Theorems.hex_40.hex_12.Thm_Formalism_MainNotions_J_dZ0_eq_D0_of_rankMj_of_thetaOnto

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution {eps : ℝ} (Fm : FamP eps)
    (h : ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, RankMj (Fm.D x i) ∧ ThetaOnto (Fm.D x i) (Fm.D x i).what₂.mu0) :
    SmallLevelRankEq Fm := by
  obtain ⟨x0, h⟩ := h
  exact ⟨x0, fun x hx i => dZ0_eq_D0_of_rankMj_of_thetaOnto (Fm.L x i) (h x hx i).1 (h x hx i).2⟩
end Formalism.MainNotions.J

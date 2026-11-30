-- Prove2me | solution 1 for Formalism.MainNotions.J.splitsF_of_splitsE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:01:15.032525+00:00
-- url     : https://prove2.me/submissions/0236450f-4c40-4994-a927-72f01d09ebef

import Definitions.hex_7a.hex_1a.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLu
import Definitions.hex_2a.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker
import Definitions.hex_51.hex_b9.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLx
import Theorems.hex_1d.hex_ba.Thm_Formalism_MainNotions_BridgeLemma_ncard_plOver
import Theorems.hex_1f.hex_d9.Thm_Formalism_MainNotions_BridgeLemma_splitsCompl_down
import Theorems.hex_89.hex_a3.Thm_Formalism_MainNotions_J_finrank_F_eq
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1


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
open NumberField Formalism.BasicNotions
namespace Formalism.MainNotions.J
theorem _root_.solution (D : D7) (p : ℕ) (hp : p.Prime) (h : S.SplitsE D p) : StandardLattice.SplitsF D p := by
  have hF := BridgeLemma.splitsCompl_down D.host.F D.host.E p hp h
  refine ⟨?_, fun v hv => ?_⟩
  · exact (Nat.card_coe_set_eq _).trans ((BridgeLemma.ncard_plOver D.host.F hp hF).trans (finrank_F_eq D))
  · have h1 := (hF v.asIdeal v.isMaximal hv).1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h1
end Formalism.MainNotions.J

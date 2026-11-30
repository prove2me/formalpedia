-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.model_star_c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T11:52:41.429056+00:00
-- url     : https://prove2.me/submissions/a0518496-c411-47df-8986-3f0a640badd2

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_5c.hex_98.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_sc_star
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) (l : Fin P.r) :
    star (L.p l) = -L.pb l ∧ star (L.c l) = L.cb l ∧ star (L.ci l) = L.cbi l := by
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, -⟩ := hM
  refine ⟨?_, ?_, ?_⟩
  · rw [hp, hpb, MA.pA, MA.pbA, sc_star, MA.sc, MA.sc, ← map_neg]
    congr 1
    refine Prod.ext rfl ?_
    show MulOpposite.op _ = -MulOpposite.op (-_)
    rw [← MulOpposite.op_neg, neg_neg]
    rfl
  · rw [hc, hcb, MA.cA, sc_star]; rfl
  · rw [hci, hcbi, MA.ciA, sc_star]; rfl
end Formalism.FourierDecayAlt.P.NormalFormRelations

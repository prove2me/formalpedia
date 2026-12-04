-- Prove2me | solution 1 for Formalism.MainNotions.Ext.CutA.tau_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:53:36.426163+00:00
-- url     : https://prove2.me/submissions/55230091-ad83-45ab-94fc-6f75cda7053d

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Theorems.hex_25.hex_fc.Thm_Formalism_MainNotions_Ext_CutA_tauK_add
import Theorems.hex_9e.hex_ff.Thm_Formalism_MainNotions_Ext_CutA_tauKc_add
import Theorems.hex_7f.hex_f6.Thm_Formalism_MainNotions_Ext_CutA_tauK_one
import Theorems.hex_e9.hex_20.Thm_Formalism_MainNotions_Ext_CutA_tauKc_one
import Theorems.hex_b3.hex_6a.Thm_Formalism_MainNotions_Ext_CutA_tau_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.MainNotions.Ext.CutA
theorem _root_.solution (a : 𝓞 D.host.K) :
    tauK D lam (a : D.host.K) + tauKc D lam (a : D.host.K) =
      ((Algebra.norm ℤ (1 + a) - Algebra.norm ℤ a - 1 : ℤ) : ℂ_[p]) := by
  have h1 := tau_norm D lam (1 + a)
  have h2 := tau_norm D lam a
  have e : ((1 + a : 𝓞 D.host.K) : D.host.K) = 1 + (a : D.host.K) := by push_cast; ring
  rw [e, tauK_add, tauKc_add, tauK_one, tauKc_one] at h1
  push_cast
  linear_combination h1 - h2
end Formalism.MainNotions.Ext.CutA

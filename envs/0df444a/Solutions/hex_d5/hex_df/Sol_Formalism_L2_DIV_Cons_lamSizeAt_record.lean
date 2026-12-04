-- Prove2me | solution 1 for Formalism.L2.DIV.Cons.lamSizeAt_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:58:29.009351+00:00
-- url     : https://prove2.me/submissions/9ee631b3-2d7e-412a-af2a-19f90a2c6435

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_9c.hex_ce.Def_Formalism_LocalToGlobal_Divisibility_ZscOfNum
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_65.hex_1f.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_GZeroLogBound
import Definitions.hex_54.hex_a0.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityConstruction_RBLam
import Theorems.hex_f0.hex_05.Thm_Formalism_L2_DIV_Cons_log_card_le_unitE
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_64.hex_91.Thm_GZeroLogBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Cons
open Formalism.L2.DIV
variable {D : D7}
namespace Formalism.L2.DIV.Cons
theorem _root_.solution {G : Type} [Group G] [Fintype G] (L : SizeData₂ D) (hSG : SizeG L) (hSC : SizeCond L) (Del h0 : ℕ)
    (Nc : ℝ) (hNc : 0 ≤ Nc) (hc : Fintype.card G = D.what₂.restRowsFiniteGroupCard) (s : ℕ) (cs : ℝ)
    (hs : Real.log (s : ℝ) ≤ cs * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc)) :
    LamSizeAt (G := G) (ofRecord D L Del h0) Nc s (2 + cs) := by
  have h1 := log_card_le_unitE (G := G) L hSG hSC Del h0 Nc hNc hc
  unfold LamSizeAt
  have key : (2 + cs) * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc) =
      2 * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc) + cs * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc) := by
    ring
  show Real.log (Fintype.card G) + Real.log (s : ℝ) ≤ (2 + cs) * ((D.R.m : ℝ) * (ofRecord D L Del h0).unitE Nc)
  rw [key]
  linarith
end Formalism.L2.DIV.Cons

-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.sc_bp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:36:11.711058+00:00
-- url     : https://prove2.me/submissions/a8d52150-8fb8-44b3-a940-c4a9c1c3797c

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_ac.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_a
import Theorems.hex_24.hex_e2.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sc_Xp
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
open Formalism.D5 Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LHost
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ} (M : Lnk.Mod Fm x) (hx : Fm.x1 < x)
include hx
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution : (Fm.L x M.i0).sc.b' = bpTx x eps := by
  show (Fm.L x M.i0).sc.a / (Fm.L x M.i0).sc.X' = _
  rw [sc_a M hx, sc_Xp M hx]; rfl
end Formalism.L2.GlobalTheoryTheory.FamRec

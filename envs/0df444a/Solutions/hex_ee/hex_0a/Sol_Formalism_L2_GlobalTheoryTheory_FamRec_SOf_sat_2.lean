-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.SOf_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:49:08.210858+00:00
-- url     : https://prove2.me/submissions/7d22cd14-ad22-44a0-9565-956ff3361ebb

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_d5.hex_e9.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_mem_SOf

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
variable (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution {z z' : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∈ SOf L) (h : LChain2.prBelow z' = LChain2.prBelow z) :
    z' ∈ SOf L := by
  rw [mem_SOf] at hz ⊢
  rw [h]; exact hz
end Formalism.L2.GlobalTheoryTheory.FamRec

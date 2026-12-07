-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.mem_SOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T20:47:52.23711+00:00
-- url     : https://prove2.me/submissions/44bf63ea-568f-45d2-a56b-10b0ddf2edc4

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
import Theorems.hex_34.hex_8b.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_prOf_prime
import Theorems.hex_69.hex_2a.Thm_Formalism_LFunctionChainParameters_LChain2_mem_plOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (z : slopeLatticeData.FinPl D.what₂.LL) : z ∈ SOf L ↔ LChain2.prBelow z ∈ prOf L := by
  unfold SOf
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hz⟩
    rw [(LChain2.mem_plOver (prOf_prime L hp) z).1 hz]
    exact hp
  · intro h
    exact ⟨_, h, (LChain2.mem_plOver (prOf_prime L h) z).2 rfl⟩
end Formalism.L2.GlobalTheoryTheory.FamRec

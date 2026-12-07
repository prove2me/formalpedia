-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.FamRec.sgZ_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:24:12.10035+00:00
-- url     : https://prove2.me/submissions/3c8f2597-488d-4ca2-a95d-2bc1acd040d2

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)
namespace Formalism.L2.GlobalTheoryTheory.FamRec
theorem _root_.solution (u : D.what₂.Word) {z : slopeLatticeData.FinPl D.what₂.LL} (hz : z ∉ SOf L) : sgZ L u z = 0 := by
  show (if z ∈ SOf L then ⌊DV.ur D (plB D z) (L.sg u (plB D z))⌋ else 0) = 0
  rw [if_neg hz]
end Formalism.L2.GlobalTheoryTheory.FamRec

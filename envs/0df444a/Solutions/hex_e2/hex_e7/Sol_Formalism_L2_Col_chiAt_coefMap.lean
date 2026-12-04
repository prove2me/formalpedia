-- Prove2me | solution 1 for Formalism.L2.Col.chiAt_coefMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:30:52.196907+00:00
-- url     : https://prove2.me/submissions/d18a4345-1c4c-437a-bcca-462050521bc2

import Mathlib
import Definitions.hex_ba.hex_73.Def_Formalism_LocalToGlobal_Columns_RowForms
import Definitions.hex_40.hex_51.Def_Formalism_LocalToGlobal_Divisibility_TuplesLemmas
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_1a.hex_59.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSData
import Theorems.hex_04.hex_59.Thm_Formalism_L2_Col_extChi_coefMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable (X : Fields) (L : Type) [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L)
variable {X L ι}
variable {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (w : {w // w ∈ Pr.vGs}) (s : ℕ) :
    chiAt (Ch.coefMap (L := L) (ι := ι)) w s = (Units.map ι.toMonoidHom).comp (chiAt Ch w s) := by
  first
  | (unfold chiAt; exact extChi_coefMap ι (fun j => Ch.chi j w) s)
  | exact extChi_coefMap ι _ s
end Formalism.L2.Col

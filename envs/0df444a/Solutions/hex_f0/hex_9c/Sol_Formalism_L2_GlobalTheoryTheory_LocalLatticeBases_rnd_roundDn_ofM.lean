-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.rnd_roundDn_ofM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:40:23.50441+00:00
-- url     : https://prove2.me/submissions/d229f8cb-d1ac-479a-8bce-792862bf1333

import Definitions.hex_76.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRUpLoc
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Definitions.hex_f9.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PUpNat
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_upNat_of_tied
import Theorems.hex_9a.hex_91.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dnNat_of_tied
import Theorems.hex_8b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rnd_roundDnN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) (hL : RDnLocM Tf) : Formalism.MainNotions.product_first_zeroth_parts.RoundDn D u :=
  rnd_roundDnN Tf (upNat_of_tied Tf) (dnNat_of_tied Tf) hL
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

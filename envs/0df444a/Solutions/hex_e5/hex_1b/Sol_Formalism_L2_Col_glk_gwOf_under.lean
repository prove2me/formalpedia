-- Prove2me | solution 1 for Formalism.L2.Col.glk_gwOf_under
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:33:47.209867+00:00
-- url     : https://prove2.me/submissions/01038ab8-45fe-4825-9bf3-78218e9ea3cd

import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
import Definitions.hex_ff.hex_4d.Def_Formalism_LocalToGlobal_Columns_TiedGl
import Theorems.hex_f2.hex_84.Thm_Formalism_L2_Col_gwOf_uniq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.UG Formalism.UG.P Formalism.L2.DIV
open Formalism.L2.Forms (kv redM InJ)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
namespace Formalism.L2.Col
theorem _root_.solution (i : Fin 2) {w : Pl X.E} (hw : w ∈ Pr.vG i) :
    gwOf hc hPr i (underPl X.F w) (glk_under_mem hc hPr i hw) = ⟨w, glk_vG_le i hw⟩ :=
  (gwOf_uniq hc hPr i (underPl X.F w) (glk_under_mem hc hPr i hw) ⟨w, glk_vG_le i hw⟩
    (show (underPl X.F w).asIdeal = _ from rfl)).symm
end Formalism.L2.Col

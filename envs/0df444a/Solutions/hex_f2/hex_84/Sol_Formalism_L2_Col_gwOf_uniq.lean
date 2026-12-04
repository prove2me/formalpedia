-- Prove2me | solution 1 for Formalism.L2.Col.gwOf_uniq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:36:51.428497+00:00
-- url     : https://prove2.me/submissions/c072e0cf-9f77-4287-b718-800c767c215e

import Definitions.hex_d5.hex_75.Def_Formalism_LocalToGlobal_Columns_TiedGlCore
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Definitions.hex_e8.hex_3f.Def_Formalism_LocalToGlobal_Columns_TiedGlPl
import Theorems.hex_0e.hex_d1.Thm_Formalism_L2_Col_rlh_vGs_not_conj
import Theorems.hex_3c.hex_37.Thm_Formalism_L2_Col_rll_over_cases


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
open Formalism.L2.Forms (kv redM)
variable {X : Fields} {Pr : Primes X} (hc : Formalism.BasicNotions.CMData X.F X.E) (hPr : Pr.Ok)
namespace Formalism.L2.Col
theorem _root_.solution (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F)) (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal) (w' : Pr.vGs)
    (hw' : IsOver v w'.1) : w' = gwOf hc hPr i v h := by
  rcases rll_over_cases hc (gwOf_over hc hPr i v h) hw' with e | e
  · exact Subtype.ext e
  · exact absurd e (rlh_vGs_not_conj hPr (gwOf hc hPr i v h).2 w'.2)
end Formalism.L2.Col

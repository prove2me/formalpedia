-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.frobeniusNoKernelFamily_of_hecke_kerAtP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:38:36.319635+00:00
-- url     : https://prove2.me/submissions/1b4f62d7-42b6-4fd9-b7d7-ab45e22ab47a

import Definitions.hex_d3.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_FrobeniusNoKernelOfHeckeRamified
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_13.hex_98.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PDnDil
import Theorems.hex_68.hex_7c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_dilation_local_of_kernel_and_local_w
import Theorems.hex_6e.hex_20.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_frobenius_no_kernel_of_hecke_relations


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
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (h1 : HeckeRelationsFamily)
    (hL : ∀ (D : D7) (u : D.what₂.Word) (Tf : FormsTied D u), ChiFin Tf → LocalToGlobal₂ Tf ∧ DnDilLocW Tf) : FrobeniusNoKernelFamily :=
  frobenius_no_kernel_of_hecke_relations h1 (fun D u Tf hc => dilation_local_of_kernel_and_local_w Tf (hL D u Tf hc).1 (hL D u Tf hc).2)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.DiaMul_tied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:07:41.34274+00:00
-- url     : https://prove2.me/submissions/0c566689-7bd3-482c-8527-c2bf899ccd6c

import Definitions.hex_ba.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_AdmissibleOfSplitAndRoundTrips
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_f1.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PSplitT
import Theorems.hex_0f.hex_4e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_local_diamonds_exist_all
import Theorems.hex_6a.hex_39.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_diamond_mul_of_local_diamonds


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
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial Filter Topology
open Formalism.UG Formalism.BasicNotions Formalism.L2.Forms
open scoped TensorProduct
variable {D : D7} {u : D.what₂.Word}
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (Tf : FormsTied D u) : Formalism.MainNotions.product_first_zeroth_parts.DiaMul D u := by
  exact diamond_mul_of_local_diamonds Tf (local_diamonds_exist_all Tf)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases

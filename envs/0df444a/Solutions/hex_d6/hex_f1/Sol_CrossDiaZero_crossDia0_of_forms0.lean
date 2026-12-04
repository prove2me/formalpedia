-- Prove2me | solution 1 for CrossDiaZero.crossDia0_of_forms0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:06:48.289431+00:00
-- url     : https://prove2.me/submissions/2e9aa011-76a7-46a6-b932-452ddae6325c

import Definitions.hex_b9.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegralityOfRationalityLocal
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_d7.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Development
import Theorems.hex_47.hex_d6.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_commutes_D_distinct
import Theorems.hex_5d.hex_33.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_commutes_U_distinct


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrossDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.MainNotions.RT Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
namespace CrossDiaZero
theorem _root_.solution {D : D7} {u : D.what₂.Word} (T : Forms0 D u) (hU : UpDiaMatch0F T)
    (hD : DnDiaMatch0F T) : CrossDia0 D u :=
  fun v v' h φ hφ a => ⟨diamond_commutes_U_distinct T hU v v' h a φ hφ, diamond_commutes_D_distinct T hD v v' h a φ hφ⟩
end CrossDiaZero

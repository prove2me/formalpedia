-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.UnramifiedTrace.hecke_ramified_zero_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T18:44:46.850664+00:00
-- url     : https://prove2.me/submissions/d8bd10c4-a92b-46f8-bca5-d9a1e4600efa

import Definitions.hex_d6.hex_44.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_MulLatticeOne
import Definitions.hex_80.hex_31.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DiamondSamePlaceMatchings
import Definitions.hex_f7.hex_02.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedTrace_HeckeRamifiedZeroAll
import Theorems.hex_20.hex_ed.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_hecke_ramified_zero_of_matchings_and_du
import Theorems.hex_1f.hex_13.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedTrace_dUAll_holds
import Theorems.hex_38.hex_1a.Thm_SameDiaZero_diamond_same_place_matchings


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
namespace Formalism.L2.GlobalTheoryTheory.UnramifiedTrace
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word), HidaSetting D u → RT.ConcreteFormsLevelZero D u → HeckeRamifiedLevelZero D u :=
  Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.hecke_ramified_zero_of_matchings_and_du SameDiaZero.diamond_same_place_matchings dUAll_holds
end Formalism.L2.GlobalTheoryTheory.UnramifiedTrace

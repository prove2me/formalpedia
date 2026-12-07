-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.Br.norm_bound_of_torsion_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:39:32.585736+00:00
-- url     : https://prove2.me/submissions/b4ab0da8-d464-418a-96f6-5b0a5b08a0b5

import Definitions.hex_bd.hex_95.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_IsUnitBZMap
import Definitions.hex_e9.hex_e9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormBoundOfTorsionCharacter
import Theorems.hex_69.hex_fb.Thm_Formalism_L2_GlobalTheoryTheory_Br_normClsAt_of_tors
import Theorems.hex_e0.hex_f8.Thm_Formalism_L2_GlobalTheoryTheory_Br_norm_bound_of_classes
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Matrix NumberField
open scoped ComplexOrder
namespace Formalism.L2.GlobalTheoryTheory.Br
theorem _root_.solution (h1 : ClassMapInjective) (h2 : StabiliserMapBijective) (hT : ChiTors) : NormBoundAtInfinity :=
  norm_bound_of_classes h1 h2 (normClsAt_of_tors hT)
end Formalism.L2.GlobalTheoryTheory.Br

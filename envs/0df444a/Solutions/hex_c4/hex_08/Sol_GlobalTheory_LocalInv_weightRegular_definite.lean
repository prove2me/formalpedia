-- Prove2me | solution 1 for GlobalTheory.LocalInv.weightRegular_definite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:59:49.894691+00:00
-- url     : https://prove2.me/submissions/f6713aba-f16c-492b-8e05-3d48c3cde21e

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_f4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularDefinite
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_LocalInv_weightRegular_of_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocalInv
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
namespace GlobalTheory.LocalInv
theorem _root_.solution : ∀ (D : D7), GlobalTheory.LocalInv.WeightRegular D.nd D.naut :=
  fun D => weightRegular_of_ext D.nd D.naut D.nbc
end GlobalTheory.LocalInv

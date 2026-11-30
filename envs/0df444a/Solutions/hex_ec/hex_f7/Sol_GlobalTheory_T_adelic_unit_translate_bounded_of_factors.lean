-- Prove2me | solution 1 for GlobalTheory.T.adelic_unit_translate_bounded_of_factors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T07:10:40.445365+00:00
-- url     : https://prove2.me/submissions/3099c321-85bf-4013-bf83-984de3017c18

import Mathlib
import Definitions.hex_b0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitTranslateBoundedOfFactors
import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_2b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitTranslateBoundedOfFactorsStatement
import Theorems.hex_af.hex_74.Thm_GlobalTheory_RegSS_productUnitBounded


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.RegSS.TensorLattice → GlobalTheory.RegSS.ProductUnitBounded := by
  first | exact @GlobalTheory.RegSS.productUnitBounded | exact GlobalTheory.RegSS.productUnitBounded | (intros; apply GlobalTheory.RegSS.productUnitBounded <;> assumption)
end _root_.GlobalTheory.T

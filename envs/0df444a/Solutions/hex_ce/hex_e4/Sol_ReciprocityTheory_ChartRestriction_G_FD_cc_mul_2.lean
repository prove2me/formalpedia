-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.FD.cc_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:19:45.523801+00:00
-- url     : https://prove2.me/submissions/94dba83d-1a18-421a-8551-2588b54ba910

import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_56.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_IsIntegralCc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
theorem solution (x y : E) : cc (x * y) = cc x * cc y := by 
  exact map_mul _ x y

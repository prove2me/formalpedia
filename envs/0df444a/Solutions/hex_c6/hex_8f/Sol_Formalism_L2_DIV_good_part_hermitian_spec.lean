-- Prove2me | solution 1 for Formalism.L2.DIV.good_part_hermitian_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T11:11:22.73911+00:00
-- url     : https://prove2.me/submissions/3507900e-c196-4b37-a9f8-2f8bfb3b2ec5

import Mathlib
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_e7.hex_1f.Def_Formalism_LocalToGlobal_Divisibility_ClassSumLemmas
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Theorems.hex_69.hex_45.Thm_Formalism_L2_DIV_good_at_spec
import Theorems.hex_59.hex_51.Thm_Formalism_L2_DIV_good_part_hermitian_of_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues
namespace Formalism.L2.DIV
theorem _root_.solution : GoodPartHermitianSpec := by
  exact good_part_hermitian_of_spec good_at_spec
end Formalism.L2.DIV

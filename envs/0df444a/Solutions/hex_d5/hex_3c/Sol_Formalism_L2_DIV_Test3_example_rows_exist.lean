-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_rows_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:39:36.250151+00:00
-- url     : https://prove2.me/submissions/caba6bd8-2c92-4113-b05c-5b8ef1f57846

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_f5.hex_95.Thm_Formalism_L2_DIV_Test_tF_rows


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV Formalism.L2.DIV.Test3
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Col Formalism.L2.NCov Formalism.L2.DIV Formalism.L2.DIV.Test
namespace Formalism.L2.DIV.Test3
theorem _root_.solution (P : Subgroup G3) : exampleRationalFamily.F.RowsExist P 1 (exampleRationalFamily.toSub2 tZs3) := tF_rows P
end Formalism.L2.DIV.Test3

-- Prove2me | solution 1 for Formalism.L2.DIV.Test3.example_side_well_formed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:33:22.970696+00:00
-- url     : https://prove2.me/submissions/baf4c228-53fb-4c18-b2dd-b4220c0af7a3

import Mathlib
import Definitions.hex_56.hex_5a.Def_Formalism_LocalToGlobal_Divisibility_InertRationalAdjoint
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_8b.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_InertPartitionLePartF
import Theorems.hex_c6.hex_0a.Thm_Formalism_L2_DIV_DefFam3_side_well_formed
import Theorems.hex_20.hex_79.Thm_Formalism_L2_DIV_DefFam3_side_positive
import Theorems.hex_f9.hex_84.Thm_Formalism_L2_DIV_DefFam3_side_Types3
import Theorems.hex_a7.hex_84.Thm_Formalism_L2_DIV_Test3_example_family_ok
import Theorems.hex_4c.hex_6a.Thm_Formalism_L2_DIV_Test3_tZs3_stable
import Theorems.hex_64.hex_a9.Thm_Formalism_L2_DIV_Test3_tZs3_inBlock
import Theorems.hex_6c.hex_30.Thm_Formalism_L2_DIV_Test3_example_types_separated
import Theorems.hex_05.hex_5f.Thm_Formalism_L2_DIV_Test3_example_same_types
import Theorems.hex_d5.hex_3c.Thm_Formalism_L2_DIV_Test3_example_rows_exist
import Theorems.hex_60.hex_4e.Thm_Formalism_L2_DIV_Test_tF_WF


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
theorem _root_.solution (P : Subgroup G3) :
    (exampleRationalFamily.side3 P 1 tZs3).WF ∧ (exampleRationalFamily.side3 P 1 tZs3).Pos ∧ (exampleRationalFamily.side3 P 1 tZs3).Proviso ∧ (exampleRationalFamily.side3 P 1 tZs3).Types :=
  ⟨exampleRationalFamily.side_well_formed example_family_ok P 1 tZs3 tZs3_stable tZs3_inBlock example_types_separated,
    exampleRationalFamily.side_positive P 1 tZs3 (example_rows_exist P), (tF_WF P).2.2.1,
    exampleRationalFamily.side_Types3 example_family_ok P 1 tZs3 tZs3_stable example_types_separated (example_same_types P)⟩
end Formalism.L2.DIV.Test3

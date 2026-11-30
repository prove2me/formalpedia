-- Prove2me | solution 1 for P2M_SplitProperties_AuxEqualities_h__d78dd5b921d0
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:24:31.856689+00:00
-- url     : https://prove2.me/submissions/69cb4ea8-91b8-4292-a20b-71bf3870a4e2

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
import Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties

set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
open SplitProperties
variable {x₂ : X}
open SplitProperties.AuxEqualities
namespace SplitProperties.AuxEqualities
theorem _root_.solution (t : I) : 0 ≤ (t : ℝ) := t.2.1
end SplitProperties.AuxEqualities

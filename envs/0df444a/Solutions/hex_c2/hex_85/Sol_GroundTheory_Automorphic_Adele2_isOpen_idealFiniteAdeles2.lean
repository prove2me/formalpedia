-- Prove2me | solution 1 for GroundTheory.Automorphic.Adele2.isOpen_idealFiniteAdeles2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:06:39.459519+00:00
-- url     : https://prove2.me/submissions/6b634a4d-3cb6-4dc2-aa02-769209f501ce

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
import Theorems.hex_6f.hex_f0.Thm_GroundTheory_Automorphic_Adele2_coe_idealFiniteAdeles2
import Theorems.hex_e3.hex_27.Thm_GroundTheory_Global_isOpen_idealFiniteAdeles


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}
namespace GroundTheory.Automorphic.Adele2
theorem _root_.solution (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsOpen (idealFiniteAdeles2 I : Set (Fin 2 → 𝔸ᶠ[K])) := by
  rw [coe_idealFiniteAdeles2]
  exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_idealFiniteAdeles I
end GroundTheory.Automorphic.Adele2

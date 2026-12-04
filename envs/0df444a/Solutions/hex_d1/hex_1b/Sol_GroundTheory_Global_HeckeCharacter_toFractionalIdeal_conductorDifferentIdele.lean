-- Prove2me | solution 1 for GroundTheory.Global.HeckeCharacter.toFractionalIdeal_conductorDifferentIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:53:22.638982+00:00
-- url     : https://prove2.me/submissions/a3476028-9925-4fdf-8c44-45b96550dded

import Mathlib
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
import Definitions.hex_31.hex_4c.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremFE
import Theorems.hex_56.hex_de.Thm_GroundTheory_Global_HeckeCharacter_exists_ofFinite_toFractionalIdeal_eq
import Theorems.hex_b3.hex_42.Thm_GroundTheory_Global_IdeleGroup_conductor_ne_bot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
open GroundTheory.Global.HeckeCharacter
variable (χ : HeckeCharacter K)
namespace GroundTheory.Global.HeckeCharacter
theorem _root_.solution :
    toFractionalIdeal (ofFinite χ.conductorDifferentIdele) =
      idealUnit χ.conductor χ.conductor_ne_bot * differentUnit :=
  χ.exists_ofFinite_toFractionalIdeal_eq.choose_spec
end GroundTheory.Global.HeckeCharacter

-- Prove2me | solution 1 for GroundTheory.ProfCoh.finiteEmbedAboveRep_comp_finiteProjAboveRep_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:24:03.797198+00:00
-- url     : https://prove2.me/submissions/0c191edf-ccbd-4191-ad8d-3d86ab792305

import Mathlib
import Definitions.hex_b5.hex_46.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Places
import Definitions.hex_f5.hex_08.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrand
import Definitions.hex_12.hex_b2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_IsDiscreteRepCoindStabRep
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_c4.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Finite
import Theorems.hex_62.hex_03.Thm_GroundTheory_Global_IdeleGroup_finiteProjAbove_finiteEmbedAbove_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open scoped Pointwise
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.ProfCoh
theorem _root_.solution {v v' : HeightOneSpectrum (𝓞 K)}
    (h : v' ≠ v) : finiteEmbedAboveRep (L := L) v ≫ finiteProjAboveRep (L := L) v' = 0 := by
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  funext w
  change Additive.ofMul (finiteProjAbove v' (finiteEmbedAbove v fun w => (y w).toMul) w) = 0
  rw [finiteProjAbove_finiteEmbedAbove_of_ne h]
  rfl
end GroundTheory.ProfCoh

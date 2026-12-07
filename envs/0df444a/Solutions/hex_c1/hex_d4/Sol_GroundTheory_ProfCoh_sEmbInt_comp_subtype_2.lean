-- Prove2me | solution 2 for GroundTheory.ProfCoh.sEmbInt_comp_subtype
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:24:14.688892+00:00
-- url     : https://prove2.me/submissions/cd2ea278-1e0b-4bf8-a1bc-b5e3a35282be

import Mathlib
import Definitions.hex_cc.hex_8b.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Decomposition
import Definitions.hex_f4.hex_24.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Infinite
import Definitions.hex_af.hex_40.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_Integral
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Definitions.hex_3d.hex_96.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_SDecomposition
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
universe u
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (S : Finset (HeightOneSpectrum (𝓞 K)))
theorem solution (v : ↥(S : Set (HeightOneSpectrum (𝓞 K)))ᶜ) :
    sEmbInt (L := L) S v ≫ Rep.subtype _ _ _ = integerInclRep v.1 ≫ finiteEmbedAboveRep v.1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp

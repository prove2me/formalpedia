-- Prove2me | Theorems.hex_24.hex_07.Thm_LateralTheory_EtaleFoundations_FreeHomPf_freePresheaf_map_generator
-- name    : LateralTheory.EtaleFoundations.FreeHomPf.freePresheaf_map_generator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:21.504763+00:00
-- url     : https://prove2.me/theorems/24078e3a-a7ba-5b96-81d9-91439c018ccb
-- title:
--   Free Hom Pf: free Presheaf map generator
-- statement:
--   The Free Hom Pf construction uses the free Presheaf map generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreeSheafHomUniversalPropertyHolds.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreeSheafHomUniversalPropertyHolds.lean#L26-L29

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_28.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafUniversalProperty
import Definitions.hex_99.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleFreeSheafHomUniversalPropertyHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.FreeHomPf
variable (R : Type) [CommRing R]

theorem LateralTheory.EtaleFoundations.FreeHomPf.freePresheaf_map_generator {P Q : PSh} (f : P ⟶ Q) (U : Scheme.{0}) (x : P.obj (op U)) :
    (((freeP R).map f).app (op U)).hom (ModuleCat.freeMk (ULift.up x) : ((freeP R).obj P).obj (op U)) =
      (ModuleCat.freeMk (ULift.up (f.app (op U) x)) : ((freeP R).obj Q).obj (op U)) := by sorry

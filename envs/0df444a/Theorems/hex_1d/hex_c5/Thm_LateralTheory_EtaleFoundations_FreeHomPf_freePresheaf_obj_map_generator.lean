-- Prove2me | Theorems.hex_1d.hex_c5.Thm_LateralTheory_EtaleFoundations_FreeHomPf_freePresheaf_obj_map_generator
-- name    : LateralTheory.EtaleFoundations.FreeHomPf.freePresheaf_obj_map_generator
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:52:21.913158+00:00
-- url     : https://prove2.me/theorems/1dc5cc41-57aa-58a6-824c-a7cb534da70e
-- title:
--   Free Hom Pf: free Presheaf obj map generator
-- statement:
--   The Free Hom Pf construction uses the free Presheaf obj map generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreeSheafHomUniversalPropertyHolds.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleFreeSheafHomUniversalPropertyHolds.lean#L31-L34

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

theorem LateralTheory.EtaleFoundations.FreeHomPf.freePresheaf_obj_map_generator (P : PSh) {V U : Scheme.{0}} (g : V ⟶ U) (x : P.obj (op U)) :
    (((freeP R).obj P).map g.op).hom (ModuleCat.freeMk (ULift.up x) : ((freeP R).obj P).obj (op U)) =
      (ModuleCat.freeMk (ULift.up (P.map g.op x)) : ((freeP R).obj P).obj (op V)) := by sorry

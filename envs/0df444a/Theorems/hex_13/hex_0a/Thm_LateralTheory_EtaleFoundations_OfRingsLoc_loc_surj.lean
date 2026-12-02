-- Prove2me | Theorems.hex_13.hex_0a.Thm_LateralTheory_EtaleFoundations_OfRingsLoc_loc_surj
-- name    : LateralTheory.EtaleFoundations.OfRingsLoc.loc_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:15.289158+00:00
-- url     : https://prove2.me/theorems/130a259f-45ca-55bc-9986-b5231323ee83
-- title:
--   Of Rings Loc: loc surj
-- statement:
--   The Of Rings Loc construction uses the loc surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L40-L47

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ea.hex_51.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSections
import Definitions.hex_2f.hex_e8.Def_Development_EtaleCohomology_TateTwists_OfRingsLocalSectionsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex Simplicial TensorProduct GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.OfRingsLoc
variable {R : Type} [CommRing R] (M : CommRingCat.{0} ⥤ ModuleCat.{1} (ULift.{1} R))

theorem LateralTheory.EtaleFoundations.OfRingsLoc.loc_surj {U : Scheme.{0}} (x : Sec (ofRings R M) U) (u : U) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V) (m : M.obj Γ(V, ⊤)),
      IsAffine V ∧ Etale j ∧ j v = u ∧ ofRings.sec M V m = Sec.res j x := by sorry

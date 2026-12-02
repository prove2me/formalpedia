-- Prove2me | Theorems.hex_0e.hex_1e.Thm_LateralTheory_EtaleFoundations_OfRingsLoc_cov_pt
-- name    : LateralTheory.EtaleFoundations.OfRingsLoc.cov_pt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T13:52:15.324132+00:00
-- url     : https://prove2.me/theorems/0e1e9a02-4314-5877-a0c5-384cc23e598c
-- title:
--   Of Rings Loc: cov pt
-- statement:
--   The Of Rings Loc construction uses the cov pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L27-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/OfRingsLocalSectionsHolds.lean#L27-L39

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
omit [CommRing R]

theorem LateralTheory.EtaleFoundations.OfRingsLoc.cov_pt {U : Scheme.{0}} (S : Sieve U) (hS : S ∈ Scheme.etaleTopology U) (u : U) :
    ∃ (V : Scheme.{0}) (j : V ⟶ U) (v : V), IsAffine V ∧ Etale j ∧ j v = u ∧ S.arrows j := by sorry

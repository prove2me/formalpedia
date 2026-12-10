-- Prove2me | Theorems.hex_00.hex_c0.Thm_GlobalTheory_T_pushout_quotient_surjective_ker_eq_map
-- name    : GlobalTheory.T.pushout_quotient_surjective_ker_eq_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T12:00:42.525321+00:00
-- url     : https://prove2.me/theorems/00c04384-c97c-5345-b06d-b765a7c651ed
-- title:
--   T: pushout quotient surjective ker eq map
-- statement:
--   The T construction uses the pushout quotient surjective ker eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushoutQuotientSurjectiveKerEqMapStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PushoutQuotientSurjectiveKerEqMapStatement.lean#L11-L12

import Mathlib
import Definitions.hex_0d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMap
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitsPatch
import Definitions.hex_94.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushoutQuotientSurjectiveKerEqMapStatement
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pushout_quotient_surjective_ker_eq_map : ∀ (R C E : Type) [CommRing R] [CommRing C] [CommRing E] (c : Ideal R) (f : R →+* C) (π : C →+* E) (χ : R ⧸ c →+* E), IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (Ideal.Quotient.mk c)) (CommRingCat.ofHom π) (CommRingCat.ofHom χ) → Function.Surjective π ∧ RingHom.ker π = c.map f := by sorry

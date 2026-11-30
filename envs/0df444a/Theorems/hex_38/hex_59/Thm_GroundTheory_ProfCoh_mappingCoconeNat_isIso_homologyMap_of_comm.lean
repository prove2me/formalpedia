-- Prove2me | Theorems.hex_38.hex_59.Thm_GroundTheory_ProfCoh_mappingCoconeNat_isIso_homologyMap_of_comm
-- name    : GroundTheory.ProfCoh.mappingCoconeNat.isIso_homologyMap_of_comm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:51:05.196273+00:00
-- url     : https://prove2.me/theorems/38598204-bfa9-5c89-aa11-21d085cb8f4c
-- title:
--   mapping Cocone Nat: is Iso homology Map of comm
-- statement:
--   The mapping Cocone Nat construction uses the is Iso homology Map of comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L98-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/MackeyFormula/ConeHomotopy.lean#L98-L183

import Mathlib
import Definitions.hex_d9.hex_f1.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_ConeMap
import Definitions.hex_bb.hex_d8.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_ConeHomotopy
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
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
open GroundTheory.ProfCoh.mappingCoconeNat
variable {K L K' L' : CochainComplex (ModuleCat.{u} k) ℕ} {f : K ⟶ L} {f' : K' ⟶ L'}
  {α : K ⟶ K'} {β : L ⟶ L'}
open HomologicalComplex

theorem GroundTheory.ProfCoh.mappingCoconeNat.isIso_homologyMap_of_comm (Φ : mappingCoconeNat f ⟶ mappingCoconeNat f')
    (hfst : Φ ≫ fst f' = fst f ≫ α) (hinr : inr f ≫ Φ = shiftNegOneMap β ≫ inr f')
    (hsq : ∀ n, homologyMap f n ≫ homologyMap β n = homologyMap α n ≫ homologyMap f' n)
    (hα : ∀ n, IsIso (homologyMap α n)) (hβ : ∀ n, IsIso (homologyMap β n)) (n : ℕ) :
    IsIso (homologyMap Φ n) := by sorry

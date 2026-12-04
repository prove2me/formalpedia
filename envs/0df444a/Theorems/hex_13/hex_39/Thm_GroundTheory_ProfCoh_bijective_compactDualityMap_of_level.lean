-- Prove2me | Theorems.hex_13.hex_39.Thm_GroundTheory_ProfCoh_bijective_compactDualityMap_of_level
-- name    : GroundTheory.ProfCoh.bijective_compactDualityMap_of_level
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:48:33.608422+00:00
-- url     : https://prove2.me/theorems/1339d08d-5848-5852-abc8-aba9fc14557d
-- title:
--   Prof Coh: bijective compact Duality Map of level
-- statement:
--   The Prof Coh construction uses the bijective compact Duality Map of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L148-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Primary.lean#L148-L178

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {N q : ℕ} [NeZero N] [NeZero q] (D Dq : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  [IsDiscreteRep Dq] (j : Dq ⟶ D) (t : compactCohomologyRes φ D 3 →+ ZMod N)
  (tq : compactCohomologyRes φ Dq 3 →+ ZMod q)
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]

theorem GroundTheory.ProfCoh.bijective_compactDualityMap_of_level
    (htj : ∀ z, zmodToQZ N (t ((compactCohomologyResMap φ j 3).hom z)) = zmodToQZ q (tq z))
    (hD : Nonempty (D ≃+ ZMod N)) (hDq : Nonempty (Dq ≃+ ZMod q)) (hj : Function.Injective j.hom)
    (hM : ∀ m : M, q • m = 0) {r s : ℕ} (h : r + s = 3)
    (hq : Function.Bijective (compactDualityMap φ Dq h tq M)) :
    Function.Bijective (compactDualityMap φ D h t M) := by sorry

-- Prove2me | Theorems.hex_2a.hex_15.Thm_GroundTheory_ProfCoh_revCone_two_sub
-- name    : GroundTheory.ProfCoh.revCone_two_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:51.578267+00:00
-- url     : https://prove2.me/theorems/2a153fd4-646c-5620-9551-d63adcefa882
-- title:
--   Prof Coh: rev Cone two sub
-- statement:
--   The Prof Coh construction uses the rev Cone two sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L580-L599
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L580-L599

import Mathlib
import Definitions.hex_58.hex_3e.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_CompactCupEqCompactCupRight
import Definitions.hex_2b.hex_29.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_IsDiscreteRepResHomCoindRes
import Definitions.hex_ea.hex_6c.Def_GroundTheory_TateCohomology_CupGraded
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_95.hex_c1.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_ConeProduct
import Definitions.hex_92.hex_32.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseReverse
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
open CategoryTheory MonoidalCategory GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G) (A : Rep.{u} k G) [IsDiscreteRep A]
  (Aᵥ : ∀ v, Rep.{u} k (H v)) [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)

theorem GroundTheory.ProfCoh.revCone_two_sub (x : (cochainsComplex A).X (1 + 1))
    (y : (piComplex fun v => cochainsComplex (Aᵥ v)).X 1)
    (hx : ((cochainsComplex A).d (1 + 1) (1 + 1 + 1)).hom x = 0)
    (hy : ((localRes φ A Aᵥ a).f (1 + 1)).hom x -
      ((piComplex fun v => cochainsComplex (Aᵥ v)).d 1 (1 + 1)).hom y = 0) :
    ((revCone φ A Aᵥ a).f (1 + 1)).hom (compactMkSucc φ A Aᵥ a x y) - compactMkSucc φ A Aᵥ a x y =
      ((compactCochains φ A Aᵥ a).d (0 + 1) (0 + 1 + 1)).hom
        (compactMkSucc φ A Aᵥ a (n := 0) (revHtpyTwoLC x) (-piRevHtpyOne Aᵥ y)) := by sorry

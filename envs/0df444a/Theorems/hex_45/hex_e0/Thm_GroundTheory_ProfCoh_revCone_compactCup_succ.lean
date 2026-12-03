-- Prove2me | Theorems.hex_45.hex_e0.Thm_GroundTheory_ProfCoh_revCone_compactCup_succ
-- name    : GroundTheory.ProfCoh.revCone_compactCup_succ
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T00:44:48.154586+00:00
-- url     : https://prove2.me/theorems/45e00e4b-6ed5-5f84-98d8-7ca80895d0fa
-- title:
--   Prof Coh: rev Cone compact Cup succ
-- statement:
--   The Prof Coh construction uses the rev Cone compact Cup succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L699-L737
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L699-L737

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
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C]
set_option maxHeartbeats 1600000

theorem GroundTheory.ProfCoh.revCone_compactCup_succ (μ : A ⊗ B ⟶ C) {r s m : ℕ} (h : r + 1 + s = m + 1)
    (h' : s + (r + 1) = m + 1) (x : (cochainsComplex A).X (r + 1))
    (y : (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom A)).X r)
    (z : (cochainsComplex B).X s) :
    ((revCone φ C (fun v => Rep.res (φ v).toMonoidHom C) (fun _ => 𝟙 _)).f (m + 1)).hom
        ((compactCupLeibnizRes φ μ).μ h
          (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) x y) z) =
      (-1 : k) ^ ((r + 1) * s) •
        (compactCupRightLeibnizRes φ ((β_ B A).hom ≫ μ)).μ h'
          (((revLC B).f s).hom z) (((revCone φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _)).f (r + 1)).hom
            (compactMkSucc φ A (fun v => Rep.res (φ v).toMonoidHom A) (fun _ => 𝟙 _) x y)) := by sorry

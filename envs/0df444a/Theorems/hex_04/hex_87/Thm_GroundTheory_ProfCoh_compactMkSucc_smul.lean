-- Prove2me | Theorems.hex_04.hex_87.Thm_GroundTheory_ProfCoh_compactMkSucc_smul
-- name    : GroundTheory.ProfCoh.compactMkSucc_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T00:44:51.28933+00:00
-- url     : https://prove2.me/theorems/04876afd-f73e-593b-97be-745f8a2ec480
-- title:
--   Prof Coh: compact Mk Succ smul
-- statement:
--   The Prof Coh construction uses the compact Mk Succ smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L685-L690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseReverse.lean#L685-L690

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

theorem GroundTheory.ProfCoh.compactMkSucc_smul {D : Rep.{u} k G} [IsDiscreteRep D] {n : ℕ} (c : k)
    (x : (cochainsComplex D).X (n + 1))
    (y : (piComplex fun v => cochainsComplex (Rep.res (φ v).toMonoidHom D)).X n) :
    c • compactMkSucc φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) x y =
      compactMkSucc φ D (fun v => Rep.res (φ v).toMonoidHom D) (fun _ => 𝟙 _) (c • x) (c • y) := by sorry

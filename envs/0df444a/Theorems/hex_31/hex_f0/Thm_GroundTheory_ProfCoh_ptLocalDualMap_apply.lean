-- Prove2me | Theorems.hex_31.hex_f0.Thm_GroundTheory_ProfCoh_ptLocalDualMap_apply
-- name    : GroundTheory.ProfCoh.ptLocalDualMap_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:39:12.162028+00:00
-- url     : https://prove2.me/theorems/31f00ff1-54a4-56b0-95a3-ff05e2206895
-- title:
--   Prof Coh: pt Local Dual Map apply
-- statement:
--   The Prof Coh construction uses the pt Local Dual Map apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L122-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L122-L128

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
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
variable (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
variable (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)

theorem GroundTheory.ProfCoh.ptLocalDualMap_apply [Fintype ι] {r s : ℕ} (h : r + s = 2)
    (ξ : ∀ v, cohomology (Rep.res (φ v).toMonoidHom M) r) (y : cohomology (dualRep D M) s) :
    ptLocalDualMap φ D M inv h ξ y =
      ∑ v, ptLocalPairing φ D M inv v h (ξ v) (ptRes φ (dualRep D M) v s y) := by sorry

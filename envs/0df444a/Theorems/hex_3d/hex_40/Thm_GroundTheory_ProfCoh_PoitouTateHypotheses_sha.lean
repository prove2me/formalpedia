-- Prove2me | Theorems.hex_3d.hex_40.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_sha
-- name    : GroundTheory.ProfCoh.PoitouTateHypotheses.sha
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T00:06:36.581283+00:00
-- url     : https://prove2.me/theorems/3d40422a-5c79-56ed-ace2-32e94092b4f2
-- title:
--   Poitou Tate Hypotheses: sha
-- statement:
--   The Poitou Tate Hypotheses construction uses the sha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Abstract.lean#L279-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/Abstract.lean#L279-L291

import Mathlib
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateHypotheses
variable {φ D t inv} (P : PoitouTateHypotheses φ D t inv)
include P

theorem GroundTheory.ProfCoh.PoitouTateHypotheses.sha (hM : ∀ m : M, n • m = 0) :
    Finite (ptSha φ M 1) ∧ Finite (ptSha φ (dualRep D M) 2) ∧
      Function.Bijective (ptShaPairing φ D M t) ∧ Function.Bijective (ptShaPairing φ D M t).flip := by sorry

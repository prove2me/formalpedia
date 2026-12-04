-- Prove2me | Theorems.hex_33.hex_85.Thm_GroundTheory_ProfCoh_ptShaPairing_apply
-- name    : GroundTheory.ProfCoh.ptShaPairing_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:53:19.998574+00:00
-- url     : https://prove2.me/theorems/3385394a-e8e7-5058-8244-72c44350765e
-- title:
--   Prof Coh: pt Sha Pairing apply
-- statement:
--   The Prof Coh construction uses the pt Sha Pairing apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L189-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoitouTate/PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero.lean#L189-L196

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
variable {n : ℕ} (t : compactCohomologyRes φ D 3 →+ ZMod n)

theorem GroundTheory.ProfCoh.ptShaPairing_apply (x : compactCohomologyRes φ M 1) (y : ptSha φ (dualRep D M) 2) :
    ptShaPairing φ D M t ⟨_, ptCompactToGlobal_mem_ptSha φ M x⟩ y =
      ptCompactDualMap φ D M t (show 1 + 2 = 3 from rfl) x y := by sorry

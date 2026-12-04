-- Prove2me | Theorems.hex_35.hex_d9.Thm_P2M_GroundTheory_ProfCoh_compactRes_exact__f970d8f092a3
-- name    : P2M_GroundTheory_ProfCoh_compactRes_exact__f970d8f092a3
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:29:43.731126+00:00
-- url     : https://prove2.me/theorems/35d90701-c98b-540f-b9df-c9fcd6dbf242
-- title:
--   P2 M Ground Theory Prof Coh compact Res exact  f970d8f092a3: P2 M Ground Theory Prof Coh compact Res exact  f970d8f092a3
-- statement:
--   The P2 M Ground Theory Prof Coh compact Res exact  f970d8f092a3 construction uses the P2 M Ground Theory Prof Coh compact Res exact  f970d8f092a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L50-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs/Devissage.lean#L50-L54

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_3d.hex_f8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_comp
import Theorems.hex_94.hex_e8.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_zero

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
  {S : ShortComplex (Rep.{u} k G)} [IsDiscreteRep S.X₁] [IsDiscreteRep S.X₂] [IsDiscreteRep S.X₃]
variable (hS : S.ShortExact)
include hS

theorem P2M_GroundTheory_ProfCoh_compactRes_exact__f970d8f092a3 (n : ℕ) :
    (ShortComplex.mk (compactCohomologyResMap φ S.f n) (compactCohomologyResMap φ S.g n)
      (by rw [← compactCohomologyResMap_comp, S.zero, compactCohomologyResMap_zero])).Exact := by sorry

alias «GroundTheory».«ProfCoh».«compactRes_exact₂» := P2M_GroundTheory_ProfCoh_compactRes_exact__f970d8f092a3

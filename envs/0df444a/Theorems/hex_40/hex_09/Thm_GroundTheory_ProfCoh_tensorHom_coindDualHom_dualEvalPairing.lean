-- Prove2me | Theorems.hex_40.hex_09.Thm_GroundTheory_ProfCoh_tensorHom_coindDualHom_dualEvalPairing
-- name    : GroundTheory.ProfCoh.tensorHom_coindDualHom_dualEvalPairing
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:47:58.417803+00:00
-- url     : https://prove2.me/theorems/40095e45-3dbe-5e64-ba47-c5d635bd257e
-- title:
--   Prof Coh: tensor Hom coind Dual Hom dual Eval Pairing
-- statement:
--   The Prof Coh construction uses the tensor Hom coind Dual Hom dual Eval Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L96-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincarePairs.lean#L96-L107

import Mathlib
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Definitions.hex_c2.hex_3f.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_MackeyCup
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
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
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
omit [NeZero n] [IsDiscreteRep D]

theorem GroundTheory.ProfCoh.tensorHom_coindDualHom_dualEvalPairing (U : OpenSubgroup G) :
    (coindDualHom (U : Subgroup G) (ULift.{u} (ZMod n)) D ⊗ₘ
        𝟙 (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n))) ≫
      dualEvalPairing D (Rep.coind (U : Subgroup G).subtype (zmodRep.{u} (U : Subgroup G) n)) =
    coindPairing (U : Subgroup G)
        (dualEvalPairing (Rep.res (U : Subgroup G).subtype D) (zmodRep.{u} (U : Subgroup G) n)) ≫
      coindTrace (U : Subgroup G) D := by sorry

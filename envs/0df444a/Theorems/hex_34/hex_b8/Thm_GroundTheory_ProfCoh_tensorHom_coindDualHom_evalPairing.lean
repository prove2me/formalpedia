-- Prove2me | Theorems.hex_34.hex_b8.Thm_GroundTheory_ProfCoh_tensorHom_coindDualHom_evalPairing
-- name    : GroundTheory.ProfCoh.tensorHom_coindDualHom_evalPairing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T11:17:45.397495+00:00
-- url     : https://prove2.me/theorems/34b86641-7623-5eaa-a5a8-508ce7df3cdb
-- title:
--   Prof Coh: tensor Hom coind Dual Hom eval Pairing
-- statement:
--   The Prof Coh construction uses the tensor Hom coind Dual Hom eval Pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L194-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/InducedDual.lean#L194-L201

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_28.hex_a0.Def_GroundTheory_ProfiniteCohomology_CupProducts_Projection
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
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
variable {k Γ : Type u} [CommRing k] [Group Γ] (W : Subgroup Γ) (V : Type u) [AddCommGroup V]
  [Module k V]
variable (D : Rep.{u} k Γ)
variable [W.FiniteIndex]
attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

theorem GroundTheory.ProfCoh.tensorHom_coindDualHom_evalPairing :
    (𝟙 _ ⊗ₘ coindDualHom W V D) ≫ evalPairing D (Rep.coind W.subtype (Rep.trivial k W V)) =
      coindDualPairing W V D ≫ coindTrace W D := by sorry

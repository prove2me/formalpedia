-- Prove2me | Theorems.hex_16.hex_1e.Thm_GlobalTheory_LocFinIso_toEndD_apply
-- name    : GlobalTheory.LocFinIso.toEndD_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:55.31851+00:00
-- url     : https://prove2.me/theorems/161e3134-a675-4187-bf75-3ec2d55f4908
-- title:
--   Loc Fin Iso: to End D apply
-- statement:
--   The Loc Fin Iso construction uses the to End D apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToEndDApply.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToEndDApply.lean#L49-L53

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LocFinIso
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (K : Set G) (h1 : (1 : G) ∈ K)
    (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D)

theorem GlobalTheory.LocFinIso.toEndD_apply
    (g : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)]
      (repD ρ D K h1 hmul hst).asModule) (u : D) :
    toEndD ρ D K h1 hmul hst g u =
      (repD ρ D K h1 hmul hst).asModuleEquiv (g ((repD ρ D K h1 hmul hst).asModuleEquiv.symm u)) := by sorry

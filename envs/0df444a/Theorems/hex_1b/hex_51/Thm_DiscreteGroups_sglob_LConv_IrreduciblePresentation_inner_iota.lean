-- Prove2me | Theorems.hex_1b.hex_51.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_inner_iota
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.inner_iota
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:34:13.714748+00:00
-- url     : https://prove2.me/theorems/1b51888c-12db-4d37-b98d-3df5bfaaa9cc
-- title:
--   Irreducible Presentation: inner iota
-- statement:
--   The Irreducible Presentation construction uses the inner iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L37-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L37-L38

import Definitions.hex_48.hex_35.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvCut
import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open UniformSpace
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv DiscreteGroups.sglob.LConv.IrreduciblePresentation
variable {M : Type} [AddCommGroup M] [Module ℂ M]
variable (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.inner_iota (x y : M) : ⟪iota B hB x, iota B hB y⟫_ℂ = B x y := by sorry

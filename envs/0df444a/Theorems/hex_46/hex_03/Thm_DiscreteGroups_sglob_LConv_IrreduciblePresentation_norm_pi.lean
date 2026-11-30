-- Prove2me | Theorems.hex_46.hex_03.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_norm_pi
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.norm_pi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:34:21.90508+00:00
-- url     : https://prove2.me/theorems/4603e22a-9b01-5be1-a681-38d0cb2edaf4
-- title:
--   Irreducible Presentation: norm pi
-- statement:
--   The Irreducible Presentation construction uses the norm pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L81-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L81-L84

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
variable {G : Type} [Group G] (ρ : Representation ℂ G M)
variable (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.norm_pi (g : G) (y : Hs B hB) : ‖pi B hB ρ hinv g y‖ = ‖y‖ := by sorry

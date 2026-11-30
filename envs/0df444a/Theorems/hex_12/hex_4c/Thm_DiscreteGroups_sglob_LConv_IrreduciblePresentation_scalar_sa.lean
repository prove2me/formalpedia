-- Prove2me | Theorems.hex_12.hex_4c.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_scalar_sa
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.scalar_sa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:27:33.305211+00:00
-- url     : https://prove2.me/theorems/124c5362-77f6-59f6-9cbf-6759808a7f79
-- title:
--   Irreducible Presentation: scalar sa
-- statement:
--   The Irreducible Presentation construction uses the scalar sa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L29-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L29-L81

import Definitions.hex_ce.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrPre
import Definitions.hex_84.hex_f5.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvIrrComm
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
variable {M : Type} [AddCommGroup M] [Module ℂ M] (B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (hB : IsPsd B)
variable {G : Type} [Group G] (ρ : Representation ℂ G M) (hinv : ∀ g x y, B (ρ g x) (ρ g y) = B x y)

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.scalar_sa (hext : IsExtremeForm ρ B) (S : Hs B hB →L[ℂ] Hs B hB) (hS : IsSelfAdjoint S)
    (hc : ∀ g, S * pi B hB ρ hinv g = pi B hB ρ hinv g * S) : ∃ c : ℂ, S = c • 1 := by sorry

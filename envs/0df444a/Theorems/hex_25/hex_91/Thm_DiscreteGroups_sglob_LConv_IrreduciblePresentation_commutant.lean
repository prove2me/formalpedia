-- Prove2me | Theorems.hex_25.hex_91.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_commutant
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.commutant
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:28:14.713232+00:00
-- url     : https://prove2.me/theorems/259158bb-f583-58a5-8fcc-02074e76dcb5
-- title:
--   Irreducible Presentation: commutant
-- statement:
--   The Irreducible Presentation construction uses the commutant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L83-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrComm.lean#L83-L99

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

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.commutant (hext : IsExtremeForm ρ B) (T : Hs B hB →L[ℂ] Hs B hB)
    (hT : ∀ g, T * pi B hB ρ hinv g = pi B hB ρ hinv g * T) : ∃ c : ℂ, T = c • 1 := by sorry

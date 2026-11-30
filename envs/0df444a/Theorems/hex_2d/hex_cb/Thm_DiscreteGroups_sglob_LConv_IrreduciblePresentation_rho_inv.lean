-- Prove2me | Theorems.hex_2d.hex_cb.Thm_DiscreteGroups_sglob_LConv_IrreduciblePresentation_rho_inv
-- name    : DiscreteGroups.sglob.LConv.IrreduciblePresentation.rho_inv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:19:45.992027+00:00
-- url     : https://prove2.me/theorems/2dcbabd9-70c2-56aa-ba00-23d1c3d004dd
-- title:
--   Irreducible Presentation: rho inv
-- statement:
--   The Irreducible Presentation construction uses the rho inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L56-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/LConvIrrPre.lean#L56-L56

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

theorem DiscreteGroups.sglob.LConv.IrreduciblePresentation.rho_inv (g : G) (x : M) : ρ g⁻¹ (ρ g x) = x := by sorry

-- Prove2me | solution 1 for LateralTheory.E.RelNormPf.NormClosed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:09:48.695214+00:00
-- url     : https://prove2.me/submissions/1aca19bb-8d39-46aa-b4b0-2a2b2ba10c35

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
import Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
import Theorems.hex_f7.hex_47.Thm_LateralTheory_E_RelNormPf_closedAt_of_local

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.RelNormPf
namespace LateralTheory.E.RelNormPf
theorem _root_.solution (hL : NormLocal) : NormClosed := by
  intro Z S g _ _ hZ V hV
  have : IsSchemeTheoreticallyDominant g.toNormalization := .of_isDominant _
  refine closedAt_of_local _ (fun W => g.toNormalization.app_injective W) V fun x hx => ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g.fromNormalization x)) isOpen_univ
  have hU' : IsAffineOpen (g.fromNormalization ⁻¹ᵁ U) := hU.preimage _
  obtain ⟨f, f', e, hxf⟩ := exists_basicOpen_le_affine_inter hU' hV x ⟨hxU, hx⟩
  exact ⟨_, e ▸ g.normalization.basicOpen_le f', hxf, hL g hZ U hU f⟩
end LateralTheory.E.RelNormPf

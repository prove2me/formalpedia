-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame.wedge_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:03:53.915816+00:00
-- url     : https://prove2.me/submissions/a7c4db76-d66b-413a-890f-300acf353705

import Mathlib
import Definitions.hex_25.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitWedge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
namespace GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame
theorem _root_.solution {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    {n : ℕ} (v : Fin n → V) (hv : LinearIndependent Ω v) : exteriorPower.ιMulti Ω n v ≠ 0 := by
  have hfam := exteriorPower.ιMulti_family_linearIndependent_field (n := n) hv
  let s := Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin n)).toOrderEmbedding
  have hs : exteriorPower.ιMulti_family Ω n v s = exteriorPower.ιMulti Ω n v := by
    simp only [exteriorPower.ιMulti_family, s, Equiv.symm_apply_apply]
    rfl
  exact hs ▸ hfam.ne_zero s
end GlobalTheory.CompanionTheory.Ar.Flat.WedgeFrame

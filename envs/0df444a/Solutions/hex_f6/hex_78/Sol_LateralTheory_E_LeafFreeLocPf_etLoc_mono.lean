-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.etLoc_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:34.806136+00:00
-- url     : https://prove2.me/submissions/5e8f06bc-379a-4e90-acc8-4572f0ca3b3f

import Definitions.hex_60.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_LeafSqPf
import Definitions.hex_cb.hex_15.Def_Development_EtaleCohomology_EtaleSheaves_LeafFreeLocPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E6Cut LateralTheory.E.LeafSqPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafFreeLocPf
namespace LateralTheory.E.LeafFreeLocPf
theorem _root_.solution {T : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ T) → Prop} (hP : EtLoc T P)
    (h : ∀ V k, P V k → Q V k) : EtLoc T Q := by
  obtain ⟨S, hS, hS'⟩ := hP
  exact ⟨S, hS, fun V k hk => h V k (hS' V k hk)⟩
end LateralTheory.E.LeafFreeLocPf

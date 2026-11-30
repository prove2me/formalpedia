-- Prove2me | solution 1 for LateralTheory.E.LeafFreeLocPf.etLoc_and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:03.611793+00:00
-- url     : https://prove2.me/submissions/4d15a103-6804-49be-9c3f-3d33c3b68cde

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
theorem _root_.solution {T : Scheme.{0}} {P Q : ∀ V : Scheme.{0}, (V ⟶ T) → Prop} (hP : EtLoc T P) (hQ : EtLoc T Q) :
    EtLoc T (fun V k => P V k ∧ Q V k) := by
  obtain ⟨S, hS, hS'⟩ := hP
  obtain ⟨S', hT, hT'⟩ := hQ
  exact ⟨S ⊓ S', GrothendieckTopology.intersection_covering _ hS hT, fun V k hk => ⟨hS' V k hk.1, hT' V k hk.2⟩⟩
end LateralTheory.E.LeafFreeLocPf

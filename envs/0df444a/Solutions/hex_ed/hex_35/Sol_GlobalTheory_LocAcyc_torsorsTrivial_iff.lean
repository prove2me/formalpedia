-- Prove2me | solution 1 for GlobalTheory.LocAcyc.torsorsTrivial_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:45:13.078614+00:00
-- url     : https://prove2.me/submissions/57981de2-a52f-4dee-97b5-eb3ace397260

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_88.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivialIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
noncomputable section
open GlobalTheory GlobalTheory.LocAcyc
namespace GlobalTheory.LocAcyc
theorem _root_.solution (B : Type) [CommRing B] (q : ℕ) :
    TorsorsTrivial B q ↔ ∀ (D : Type) [CommRing D] [Algebra B D]
      (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D)), IsZModTorsor B D q act →
        Nonempty (D →ₐ[B] B) := by
  constructor
  · intro h D _ _ act hD
    exact h D hD.1 hD.2.1 hD.2.2.1 act hD.2.2.2
  · intro h D _ _ h1 h2 h3 act h4
    exact h D act ⟨h1, h2, h3, h4⟩
end GlobalTheory.LocAcyc

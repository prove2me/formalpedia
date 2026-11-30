-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mirror_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:55:46.053407+00:00
-- url     : https://prove2.me/submissions/ef982404-d2d3-483c-b93a-b6e92b796f01

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_49.hex_67.Thm_GlobalTheory_SnMass_VolN_DepCoords_sg_ne_zero
import Theorems.hex_f4.hex_73.Thm_GlobalTheory_SnMass_VolN_DepCoords_mirror

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
namespace GlobalTheory.SnMass.VolN.DepCoords
theorem _root_.solution {x : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hx : x ∈ UH (Hpk k r)) {e : ℕ}
    (he : 1 ≤ e) (hd : Dep k r e (x - 1)) {a b : Fin (2 * r + k + 1)} (hab : pos k r b = pos k r a + e)
    (hz : (x - 1) (mir k r b) (mir k r a) = 0) : (x - 1) a b = 0 := by
  have h := mirror hx he hd hab
  rw [hz, star_zero, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h).resolve_left (sg_ne_zero a)
end GlobalTheory.SnMass.VolN.DepCoords

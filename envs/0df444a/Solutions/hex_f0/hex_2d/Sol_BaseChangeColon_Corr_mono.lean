-- Prove2me | solution 1 for BaseChangeColon.Corr.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:40:38.373987+00:00
-- url     : https://prove2.me/submissions/5819061d-58d6-49bf-b316-8c6933aa1492

import Mathlib
import Definitions.hex_df.hex_f1.Def_Development_WeilBound_CoreStatements_IdealCycleValues_LengthLocQuot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BaseChangeColon BaseChangeColon.Corr
variable {R R' : Type*} [CommRing R] [CommRing R'] {φ : R →+* R'} {P' : Ideal R'} {s : R}
namespace BaseChangeColon.Corr
theorem _root_.solution (h : ∀ r : R', ∃ (n : ℕ) (g : R), φ s ^ n * r - φ g ∈ P') {Q W : Ideal R'} (hW : W.IsPrime)
    (hPQ : P' ≤ Q) (hPW : P' ≤ W) (hs : φ s ∉ W) (hle : Q.comap φ ≤ W.comap φ) : Q ≤ W := by
  intro r hr
  obtain ⟨n, g, hg⟩ := h r
  have h1 : φ g ∈ Q := by
    have := Q.sub_mem (Q.mul_mem_left (φ s ^ n) hr) (hPQ hg)
    simpa using this
  have h2 : φ g ∈ W := hle h1
  have h3 : φ s ^ n * r ∈ W := by
    simpa using W.add_mem (hPW hg) h2
  exact (hW.mem_or_mem h3).resolve_left fun h4 => hs (hW.mem_of_pow_mem _ h4)
end BaseChangeColon.Corr

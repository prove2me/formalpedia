-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.exists_last_artinLevel_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:04:54.14563+00:00
-- url     : https://prove2.me/submissions/b5b864f5-96bc-4080-9636-3b8d4889ee80

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_c4.hex_e1.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_mono
import Theorems.hex_d5.hex_6f.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_add_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hA : ∀ n, artinImage K η n ≠ ⊥) {n₀ e : ℕ}
    (hper : ∀ n, n₀ ≤ n → artinLevel K η (n + e) = artinLevel K η n + 1) {k : ℕ}
    (hk : artinLevel K η n₀ ≤ k) :
    ∃ N, artinLevel K η N ≤ k ∧ k + 1 ≤ artinLevel K η (N + 1) ∧
      n₀ + e * (k - artinLevel K η n₀) ≤ N := by
  have hmono := artinLevel_mono hA
  have hiter := artinLevel_add_mul hper
  have hex : ∃ n, k < artinLevel K η n :=
    ⟨n₀ + e * (k - artinLevel K η n₀ + 1), by rw [hiter]; omega⟩
  classical
  have hF : k < artinLevel K η (Nat.find hex) := Nat.find_spec hex
  have hF0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at hF
    have := hmono (Nat.zero_le n₀)
    omega
  obtain ⟨N, hNF⟩ : ∃ N, N + 1 = Nat.find hex := ⟨Nat.find hex - 1, by omega⟩
  refine ⟨N, ?_, by rw [hNF]; exact hF, ?_⟩
  · have := Nat.find_min hex (show N < Nat.find hex by omega)
    omega
  · by_contra hlt
    push Not at hlt
    have := hmono (show Nat.find hex ≤ n₀ + e * (k - artinLevel K η n₀) by omega)
    rw [hiter] at this
    omega
end GroundTheory.PAdicHodge.SenTateChar

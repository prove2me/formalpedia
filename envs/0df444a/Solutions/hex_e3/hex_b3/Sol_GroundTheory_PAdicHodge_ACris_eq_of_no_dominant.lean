-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.eq_of_no_dominant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:12:09.736488+00:00
-- url     : https://prove2.me/submissions/2790386f-ee1c-46ac-9a51-a814dc1ecd13

import Mathlib
import Definitions.hex_d0.hex_e1.Def_GroundTheory_PAdicHodge_BCrisNewtonSlope
import Definitions.hex_62.hex_0f.Def_GroundTheory_PAdicHodge_BCrisNewtonDom
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_68.hex_d7.Def_GroundTheory_PAdicHodge_BCrisNewtonValue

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
open GroundTheory.PAdicHodge.ACris
open _root_.WittVector Laurent Polynomial WittTilt
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔹" => BDeRhamPlus (normInteger ℂ_[p]) p
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {d : ℕ} (hd : 1 ≤ d) {Fa Fb μ ρk : ℝ} (hFa : 0 < Fa) (hFb : 0 < Fb)
    (hμ : 0 < μ) (hρk : 0 < ρk) (G : ℕ → ℝ) (hG : ∀ i ≤ d, 0 ≤ G i ∧ G i ≤ ρk * μ ^ (d - i))
    (hG0 : G 0 = ρk * μ ^ d) (hGd : G d = ρk)
    (hnd : ∀ j ∈ Finset.range (d + 1), 0 < G j * Fa ^ j * Fb ^ (d - j) →
      ¬ ∀ i ∈ Finset.range (d + 1), i ≠ j →
        G i * Fa ^ i * Fb ^ (d - i) < G j * Fa ^ j * Fb ^ (d - j)) :
    Fa = μ * Fb := by
  rcases lt_trichotomy Fa (μ * Fb) with hlt | heq | hgt
  · exfalso
    refine hnd 0 (Finset.mem_range.2 (by omega)) ?_ fun i hi hi0 => ?_
    · rw [hG0]; positivity
    · have hid : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      obtain ⟨hG1, hG2⟩ := hG i hid
      have hpow : Fa ^ i < (μ * Fb) ^ i := pow_lt_pow_left₀ hlt hFa.le hi0
      have e1 : ρk * μ ^ (d - i) * (μ * Fb) ^ i * Fb ^ (d - i) = ρk * μ ^ d * Fb ^ d := by
        rw [mul_pow]
        have h1 : μ ^ (d - i) * μ ^ i = μ ^ d := by rw [← pow_add, Nat.sub_add_cancel hid]
        have h2 : Fb ^ i * Fb ^ (d - i) = Fb ^ d := by rw [← pow_add, Nat.add_sub_cancel' hid]
        calc ρk * μ ^ (d - i) * (μ ^ i * Fb ^ i) * Fb ^ (d - i)
            = ρk * (μ ^ (d - i) * μ ^ i) * (Fb ^ i * Fb ^ (d - i)) := by ring
          _ = _ := by rw [h1, h2]
      rw [hG0, Nat.sub_zero, pow_zero, mul_one, ← e1]
      calc G i * Fa ^ i * Fb ^ (d - i) ≤ ρk * μ ^ (d - i) * Fa ^ i * Fb ^ (d - i) := by
            gcongr
        _ < ρk * μ ^ (d - i) * (μ * Fb) ^ i * Fb ^ (d - i) := by
            have : 0 < ρk * μ ^ (d - i) := by positivity
            have : 0 < Fb ^ (d - i) := by positivity
            gcongr
  · exact heq
  · exfalso
    refine hnd d (Finset.mem_range.2 (by omega)) ?_ fun i hi hid' => ?_
    · rw [hGd, Nat.sub_self, pow_zero, mul_one]; positivity
    · have hid : i < d := lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hid'
      obtain ⟨hG1, hG2⟩ := hG i hid.le
      have hpow : (μ * Fb) ^ (d - i) < Fa ^ (d - i) := pow_lt_pow_left₀ hgt (by positivity) (by omega)
      have e1 : ρk * Fa ^ i * Fa ^ (d - i) = ρk * Fa ^ d := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hid.le]
      rw [hGd, Nat.sub_self, pow_zero, mul_one, ← e1]
      calc G i * Fa ^ i * Fb ^ (d - i) ≤ ρk * μ ^ (d - i) * Fa ^ i * Fb ^ (d - i) := by gcongr
        _ = ρk * Fa ^ i * (μ * Fb) ^ (d - i) := by rw [mul_pow]; ring
        _ < ρk * Fa ^ i * Fa ^ (d - i) := by
            have : 0 < ρk * Fa ^ i := by positivity
            gcongr
end GroundTheory.PAdicHodge.ACris

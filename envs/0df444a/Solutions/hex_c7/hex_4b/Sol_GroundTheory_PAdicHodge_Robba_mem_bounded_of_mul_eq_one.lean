-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Robba.mem_bounded_of_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:45:42.842873+00:00
-- url     : https://prove2.me/submissions/fd2c8e63-a409-44d9-9c95-d3bc132cd742

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Theorems.hex_51.hex_1e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_single_zero_one
import Theorems.hex_1e.hex_09.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_single_zero_one
import Theorems.hex_fc.hex_c7.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_le_gaussNorm
import Theorems.hex_54.hex_93.Thm_GroundTheory_PAdicHodge_Laurent_cmul_zero
import Theorems.hex_fc.hex_06.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_cmul
import Theorems.hex_a8.hex_45.Thm_GroundTheory_PAdicHodge_Laurent_highIndex_le_lowIndex
import Theorems.hex_b3.hex_5e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_cmul
import Theorems.hex_e4.hex_2e.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_le_highIndex
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_6a.hex_9d.Thm_GroundTheory_PAdicHodge_Laurent_zero_cmul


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
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
variable {K}
open GroundTheory.PAdicHodge.Robba
namespace GroundTheory.PAdicHodge.Robba
theorem _root_.solution {f g : Robba K} (h : f * g = 1) : f ∈ bounded K := by
  obtain ⟨r, hr0, hr1, hc⟩ := exists_common f g
  have hfg : cmul f.coeff g.coeff = Pi.single 0 1 := congrArg Robba.coeff h
  have hne : (Pi.single 0 (1 : K) : ℤ → K) ≠ 0 := fun h0 => by
    simpa using congrFun h0 0
  have hf0 : f.coeff ≠ 0 := fun h0 => hne (by rw [← hfg, h0, zero_cmul])
  have hg0 : g.coeff ≠ 0 := fun h0 => hne (by rw [← hfg, h0, cmul_zero])
  have pos : ∀ ρ, r ≤ ρ → 0 < ρ := fun ρ hρ => hr0.trans_le hρ

  have key : ∀ ρ, r ≤ ρ → ρ < 1 → lowIndex f.coeff ρ = highIndex f.coeff ρ ∧
      lowIndex g.coeff ρ = -lowIndex f.coeff ρ ∧ highIndex g.coeff ρ = -lowIndex f.coeff ρ := by
    intro ρ h1 h2
    have hρ := pos ρ h1
    obtain ⟨cf, cg⟩ := hc ρ h1 h2
    have e1 := lowIndex_cmul hρ cf cg hf0 hg0
    have e2 := highIndex_cmul hρ cf cg hf0 hg0
    rw [hfg, lowIndex_single_zero_one hρ] at e1
    rw [hfg, highIndex_single_zero_one hρ] at e2
    have l1 := lowIndex_le_highIndex hρ cf hf0
    have l2 := lowIndex_le_highIndex hρ cg hg0
    refine ⟨by omega, by omega, by omega⟩

  have mono : ∀ ρ ρ', r ≤ ρ → ρ < ρ' → ρ' < 1 → lowIndex f.coeff ρ = lowIndex f.coeff ρ' := by
    intro ρ ρ' h1 h12 h2
    have h1' : r ≤ ρ' := h1.trans h12.le
    have hρ1 : ρ < 1 := h12.trans h2
    have a1 := highIndex_le_lowIndex (pos ρ h1) h12 (hc ρ h1 hρ1).1 (hc ρ' h1' h2).1 hf0
    have a2 := highIndex_le_lowIndex (pos ρ h1) h12 (hc ρ h1 hρ1).2 (hc ρ' h1' h2).2 hg0
    obtain ⟨k1, k2, k3⟩ := key ρ h1 hρ1
    obtain ⟨k1', k2', k3'⟩ := key ρ' h1' h2
    omega
  set N := lowIndex f.coeff r
  have hN : ∀ ρ, r ≤ ρ → ρ < 1 → ∀ n, ‖f.coeff n‖ * ρ ^ n ≤ ‖f.coeff N‖ * ρ ^ N := by
    intro ρ h1 h2 n
    have hL : lowIndex f.coeff ρ = N := by
      rcases h1.lt_or_eq with h | h
      · exact (mono r ρ le_rfl h h2).symm
      · subst h; rfl
    have hmem := lowIndex_mem (pos ρ h1) (hc ρ h1 h2).1 hf0
    rw [hL] at hmem
    rw [show ‖f.coeff N‖ * ρ ^ N = gaussNorm f.coeff ρ from hmem]
    exact (hc ρ h1 h2).1.le_gaussNorm n
  refine ⟨‖f.coeff N‖, Set.forall_mem_range.2 fun n => ?_⟩
  have hlim : Tendsto (fun ρ : ℝ => ‖f.coeff N‖ * ρ ^ (N - n)) (𝓝[<] 1)
      (𝓝 (‖f.coeff N‖ * (1 : ℝ) ^ (N - n))) :=
    (((continuousAt_zpow₀ (1 : ℝ) (N - n) (Or.inl one_ne_zero)).tendsto).const_mul _).mono_left
      nhdsWithin_le_nhds
  rw [one_zpow, mul_one] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with ρ hρ
  have hρ0 := pos ρ hρ.1.le
  have := hN ρ hρ.1.le hρ.2 n
  have hpos : 0 < ρ ^ n := zpow_pos hρ0 n
  rw [show ρ ^ (N - n) = ρ ^ N / ρ ^ n by rw [zpow_sub₀ hρ0.ne'], mul_div_assoc',
    le_div_iff₀ hpos]
  exact this
end GroundTheory.PAdicHodge.Robba

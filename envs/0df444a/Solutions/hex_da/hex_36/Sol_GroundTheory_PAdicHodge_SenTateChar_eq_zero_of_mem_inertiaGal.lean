-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.eq_zero_of_mem_inertiaGal
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:24.722055+00:00
-- url     : https://prove2.me/submissions/70dd4c63-3d2b-434d-8864-7d5f50631427

import Mathlib
import Definitions.hex_ad.hex_a5.Def_GroundTheory_PAdicHodge_SenTateCharTrace
import Definitions.hex_52.hex_95.Def_GroundTheory_PAdicHodge_SenTateCharQp
import Definitions.hex_91.hex_fc.Def_GroundTheory_PAdicHodge_SenTateCharacters
import Theorems.hex_f3.hex_cb.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_le_of_conductor_le
import Theorems.hex_cb.hex_d0.Thm_GroundTheory_PAdicHodge_SenTateChar_artinImage_ne_bot
import Theorems.hex_cb.hex_b3.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_add
import Theorems.hex_f2.hex_cd.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_spec
import Theorems.hex_07.hex_05.Thm_GroundTheory_PAdicHodge_SenTateChar_charTower_mono
import Theorems.hex_c0.hex_e6.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_one_of_forall_mem_unitsOneAdd
import Theorems.hex_ea.hex_7f.Thm_GroundTheory_PAdicHodge_SenTateChar_eq_zero_of_tower
import Theorems.hex_5a.hex_1f.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_level
import Theorems.hex_06.hex_e5.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_map_pow_unitFiltrationUnits
import Theorems.hex_98.hex_56.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_charTower
import Theorems.hex_c1.hex_e0.Thm_GroundTheory_PAdicHodge_SenTateChar_fixingSubgroup_charTower
import Theorems.hex_85.hex_1c.Thm_GroundTheory_PAdicHodge_SenTateChar_isAbelianGalois_charTower
import Theorems.hex_9e.hex_b7.Thm_GroundTheory_PAdicHodge_SenTateChar_map_mem_charTower
import Theorems.hex_66.hex_04.Thm_GroundTheory_PAdicHodge_SenTateChar_mem_charTowerGal
import Theorems.hex_16.hex_9e.Thm_GroundTheory_PAdicHodge_SenTateChar_nrm_normTrace_charTower_le
import Theorems.hex_aa.hex_5e.Thm_GroundTheory_PAdicHodge_SenTateChar_pow_prime_pow_mem_not_mem
import Theorems.hex_79.hex_14.Thm_GroundTheory_PAdicHodge_SenTateChar_unitsOneAdd_antitone
import Theorems.hex_16.hex_84.Thm_GroundTheory_PAdicHodge_nrm_mul
import Theorems.hex_3b.hex_6f.Thm_GroundTheory_PAdicHodge_nrm_zpow
import Theorems.hex_cd.hex_6e.Thm_P2M_GroundTheory_PAdicHodge_SenTateChar_nrm_le_nrm_iff_norm_le__13fff41cceb4
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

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
open CyclNorms GroundTheory.LocalField ValuativeRel SenTateChar
variable {p : ℕ} [hp : Fact p.Prime]
open GroundTheory.PAdicHodge.SenTateChar
variable {K : IntermediateField ℚ_[p] (PadicAlgCl p)} [FiniteDimensional ℚ_[p] K]
  {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
theorem solution (hη : Continuous η) {τ : Gal(PadicAlgCl p/K)}
    (hτ : τ ∈ inertiaGal K) (hτ2 : η τ ∈ unitsOneAdd p 2) (hτ1 : η τ ≠ 1) {x : ℂ_[p]}
    (hx : ∀ σ : Gal(PadicAlgCl p/K), algebraMap ℚ_[p] ℂ_[p] ((η σ : ℤ_[p]) : ℚ_[p]) * (σ • x) = x) :
    x = 0 := by
  have hA := artinImage_ne_bot hη hτ hτ2 hτ1
  have hfin : ∀ k, FiniteDimensional K (charTower η k) := fun k => finiteDimensional_charTower hη k
  have : IsAbelianGalois K (charTower η 2) := isAbelianGalois_charTower hη 2

  have h2 : ∀ n, conductor (charTower η 2) ≤ n → 2 ≤ artinLevel K η n := by
    intro n hn
    obtain ⟨-, a, ha, ha'⟩ := artinLevel_spec (hA n)
    have ha2 := artinImage_le_of_conductor_le hη hn ha
    by_contra hlt
    push Not at hlt
    exact ha' (unitsOneAdd_antitone (by omega) ha2)

  obtain ⟨n₁, hn₁⟩ := exists_map_pow_unitFiltrationUnits (K := K) p
  set n₀ := max (conductor (charTower η 2)) n₁
  have hper : ∀ n, n₀ ≤ n →
      artinLevel K η (n + absRamificationIndex K) = artinLevel K η n + 1 :=
    fun n hn => artinLevel_add hη hA (h2 n (le_of_max_le_left hn)) (hn₁ n (le_of_max_le_right hn))
  have h2₀ : 2 ≤ artinLevel K η n₀ := h2 n₀ (le_max_left _ _)

  obtain ⟨b, hb, hb'⟩ := exists_level hτ1
  have hb2 : 2 ≤ b := by
    by_contra hlt
    push Not at hlt
    exact hb' (unitsOneAdd_antitone (by omega) hτ2)

  set π : PadicAlgCl p := algebraMap K (PadicAlgCl p) (baseUnif K : K)
  set C : ℝ := ‖π ^ (-(2 * absRamificationIndex K : ℤ))‖
  have hbound : ∀ n, max (artinLevel K η n₀) b ≤ n → ∀ m, ∀ y ∈ charTower η m,
      ‖normTrace (charTower η n) y‖ ≤ C * ‖y‖ := by
    intro n hn m y hy
    have h := nrm_normTrace_charTower_le hη hA le_rfl h2₀ hper hb2 hb hb'
      (le_of_max_le_right hn) (le_of_max_le_left hn) hy
    have e : baseUnifNrm K (PadicAlgCl p) ^ (-(2 * absRamificationIndex K : ℝ)) =
        nrm K (π ^ (-(2 * absRamificationIndex K : ℤ))) := by
      rw [nrm_zpow, ← Real.rpow_intCast]
      push_cast
      rfl
    rw [e, ← nrm_mul, nrm_le_nrm_iff_norm_le', norm_mul] at h
    exact h
  refine eq_zero_of_tower K η (charTower η) (charTower_mono η)
    (fun σ k y hy => map_mem_charTower hη σ hy) (fun σ hσ => ?_) C (max (artinLevel K η n₀) b)
    hbound (fun n hn => ?_) hx
  · refine eq_one_of_forall_mem_unitsOneAdd fun k => ?_
    have := hσ k
    rwa [fixingSubgroup_charTower hη, mem_charTowerGal] at this
  · obtain ⟨h1, h1'⟩ := pow_prime_pow_mem_not_mem hb2 hb hb' (n - b)
    rw [Nat.add_sub_cancel' (le_of_max_le_right hn)] at h1 h1'
    refine ⟨τ ^ p ^ (n - b), ?_, ?_⟩
    · rw [fixingSubgroup_charTower hη, mem_charTowerGal, map_pow]
      exact h1
    · rw [map_pow]
      intro h
      exact h1' (h ▸ one_mem _)

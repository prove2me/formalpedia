-- Prove2me | solution 1 for GroundTheory.PAdicHodge.SenTateChar.nrm_sub_le_of_mem_unitsOneAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:21:29.694957+00:00
-- url     : https://prove2.me/submissions/ffedc34c-c887-47f8-aa65-45fac43395f8

import Mathlib
import Definitions.hex_83.hex_46.Def_GroundTheory_PAdicHodge_SenTateCharTower
import Definitions.hex_03.hex_75.Def_GroundTheory_PAdicHodge_SenTateCharUnitPow
import Definitions.hex_fe.hex_77.Def_GroundTheory_PAdicHodge_SenTateCharLevels
import Theorems.hex_c4.hex_e1.Thm_GroundTheory_PAdicHodge_SenTateChar_artinLevel_mono
import Theorems.hex_7e.hex_fc.Thm_GroundTheory_PAdicHodge_SenTateChar_restrictNormalHom_mem_upperRamificationGroup_iff_level
import Theorems.hex_c9.hex_72.Thm_GroundTheory_PAdicHodge_SenTateChar_exists_last_artinLevel_le
import Theorems.hex_ba.hex_dd.Thm_GroundTheory_PAdicHodge_SenTateChar_le_herbrandPsi_div_ramificationIndex
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_fc.hex_81.Thm_GroundTheory_LocalField_herbrandPsi_strictMono
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_7c.hex_99.Thm_GroundTheory_LocalField_ramificationIndex_pos
import Theorems.hex_98.hex_56.Thm_GroundTheory_PAdicHodge_SenTateChar_finiteDimensional_charTower
import Theorems.hex_85.hex_1c.Thm_GroundTheory_PAdicHodge_SenTateChar_isAbelianGalois_charTower
import Theorems.hex_79.hex_14.Thm_GroundTheory_PAdicHodge_SenTateChar_unitsOneAdd_antitone
import Theorems.hex_9d.hex_1c.Thm_GroundTheory_PAdicHodge_baseUnifNrm_pos
import Theorems.hex_89.hex_44.Thm_GroundTheory_PAdicHodge_nrm_nonneg
import Theorems.hex_46.hex_1e.Thm_GroundTheory_PAdicHodge_nrm_sub_le_of_mem_lowerRamificationGroup
import Theorems.hex_49.hex_a5.Thm_GroundTheory_PAdicHodge_unifNrm_lt_one
import Theorems.hex_aa.hex_74.Thm_GroundTheory_PAdicHodge_unifNrm_pos
import Theorems.hex_e2.hex_3e.Thm_GroundTheory_PAdicHodge_unifNrm_pow_ramificationIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.SenTateChar
open CyclNorms GroundTheory.LocalField ValuativeRel
variable {p : ℕ} [hp : Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
  [FiniteDimensional ℚ_[p] K] {η : Gal(PadicAlgCl p/K) →* ℤ_[p]ˣ}
namespace GroundTheory.PAdicHodge.SenTateChar
theorem _root_.solution (hη : Continuous η) (hA : ∀ n, artinImage K η n ≠ ⊥)
    {n' n₀ e : ℕ} (hn' : n' ≤ n₀) (h2 : 2 ≤ artinLevel K η n')
    (hper : ∀ n, n₀ ≤ n → artinLevel K η (n + e) = artinLevel K η n + 1)
    {k : ℕ} (hk : artinLevel K η n₀ ≤ k) {σ : Gal(PadicAlgCl p/K)} (hσ : η σ ∈ unitsOneAdd p k)
    {y : PadicAlgCl p} (hy : y ∈ charTower η (k + 1)) :
    nrm K (σ y - y) ≤ baseUnifNrm K (PadicAlgCl p) ^ ((e : ℝ) / p *
      ∑ i ∈ Finset.range (k - artinLevel K η n₀), (p : ℝ) ^ (-(i : ℤ))) * nrm K y := by
  have : FiniteDimensional K (charTower η (k + 1)) := finiteDimensional_charTower hη (k + 1)
  have : IsAbelianGalois K (charTower η (k + 1)) := isAbelianGalois_charTower hη (k + 1)
  have hmono := artinLevel_mono hA
  obtain ⟨N, hNk, hN1, hNq⟩ := exists_last_artinLevel_le hA hper hk
  have hn'N : n' ≤ N := le_trans hn' (le_trans (Nat.le_add_right _ _) hNq)
  have h2N : 2 ≤ artinLevel K η N := h2.trans (hmono hn'N)
  have hσN : AlgEquiv.restrictNormalHom (charTower η (k + 1)) σ ∈
      upperRamificationGroup K (charTower η (k + 1)) N := by
    rw [restrictNormalHom_mem_upperRamificationGroup_iff_level hη (hA N) h2N,
      min_eq_left (by omega)]
    exact unitsOneAdd_antitone hNk hσ
  have hψ0 : 0 ≤ herbrandPsi K (charTower η (k + 1)) N := by
    rw [← herbrandPsi_zero (K := K) (L := charTower η (k + 1))]
    exact herbrandPsi_strictMono.monotone (Nat.cast_nonneg N)
  obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = ⌈herbrandPsi K (charTower η (k + 1)) N⌉ :=
    ⟨_, Int.toNat_of_nonneg (Int.ceil_nonneg hψ0)⟩
  have hmem : AlgEquiv.restrictNormalHom (charTower η (k + 1)) σ ∈
      lowerRamificationGroup K (charTower η (k + 1)) (i : ℤ) := by
    rw [hi]
    exact hσN
  have h1 := nrm_sub_le_of_mem_lowerRamificationGroup (charTower η (k + 1)) hmem ⟨y, hy⟩
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (nrm_nonneg _))
  have hX := le_herbrandPsi_div_ramificationIndex hη hA hn' h2 hper hNk hN1 hNq
  have hu0 : 0 < unifNrm (charTower η (k + 1)) := unifNrm_pos _
  have hu1 : unifNrm (charTower η (k + 1)) < 1 := unifNrm_lt_one _
  have huE : unifNrm (charTower η (k + 1)) ^ ramificationIndex K (charTower η (k + 1)) =
      baseUnifNrm K (PadicAlgCl p) := unifNrm_pow_ramificationIndex _
  have hE0 : (0 : ℝ) < ramificationIndex K (charTower η (k + 1)) := by
    exact_mod_cast ramificationIndex_pos K (charTower η (k + 1))
  calc unifNrm (charTower η (k + 1)) ^ i = unifNrm (charTower η (k + 1)) ^ (i : ℝ) :=
        (Real.rpow_natCast _ i).symm
    _ ≤ unifNrm (charTower η (k + 1)) ^ herbrandPsi K (charTower η (k + 1)) N := by
        refine Real.rpow_le_rpow_of_exponent_ge hu0 hu1.le ?_
        have : ((⌈herbrandPsi K (charTower η (k + 1)) N⌉ : ℤ) : ℝ) = (i : ℝ) := by
          rw [← hi]; norm_cast
        rw [← this]
        exact Int.le_ceil _
    _ = baseUnifNrm K (PadicAlgCl p) ^
          (herbrandPsi K (charTower η (k + 1)) N / ramificationIndex K (charTower η (k + 1))) := by
        rw [← huE, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
        congr 1
        field_simp
    _ ≤ baseUnifNrm K (PadicAlgCl p) ^ ((e : ℝ) / p *
          ∑ i ∈ Finset.range (k - artinLevel K η n₀), (p : ℝ) ^ (-(i : ℤ))) :=
        Real.rpow_le_rpow_of_exponent_ge baseUnifNrm_pos
          (by rw [← huE]; exact pow_le_one₀ hu0.le hu1.le) hX
end GroundTheory.PAdicHodge.SenTateChar

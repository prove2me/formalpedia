-- Prove2me | solution 1 for GroundTheory.PAdicHodge.Laurent.exists_unit_approx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:04:42.579327+00:00
-- url     : https://prove2.me/submissions/ee48f917-3415-41a2-9527-3e23f1511342

import Mathlib
import Definitions.hex_7d.hex_1f.Def_GroundTheory_PAdicHodge_RobbaSeries
import Definitions.hex_41.hex_ba.Def_GroundTheory_PAdicHodge_HighIndexSingleZeroOne
import Definitions.hex_8e.hex_bb.Def_GroundTheory_PAdicHodge_RobbaBounded
import Definitions.hex_41.hex_d4.Def_GroundTheory_PAdicHodge_RobbaNewton
import Definitions.hex_94.hex_78.Def_GroundTheory_PAdicHodge_RobbaClosed
import Definitions.hex_25.hex_5a.Def_GroundTheory_PAdicHodge_RobbaUnitApprox
import Theorems.hex_52.hex_ea.Thm_GroundTheory_PAdicHodge_Laurent_unique_dominant_of_lowIndex_eq_highIndex
import Theorems.hex_12.hex_21.Thm_GroundTheory_PAdicHodge_Laurent_unitApprox_iter
import Theorems.hex_4b.hex_8e.Thm_GroundTheory_PAdicHodge_Laurent_ConvergesAt_add
import Theorems.hex_97.hex_b1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_assoc
import Theorems.hex_35.hex_41.Thm_GroundTheory_PAdicHodge_Laurent_cmul_comm
import Theorems.hex_8f.hex_8d.Thm_GroundTheory_PAdicHodge_Laurent_cmul_rearrange
import Theorems.hex_d2.hex_89.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_left
import Theorems.hex_63.hex_f1.Thm_GroundTheory_PAdicHodge_Laurent_cmul_single_zero_one
import Theorems.hex_54.hex_a2.Thm_GroundTheory_PAdicHodge_Laurent_domTail_spec
import Theorems.hex_c6.hex_97.Thm_GroundTheory_PAdicHodge_Laurent_eq_single_cmul_domTail
import Theorems.hex_cf.hex_6d.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_le_max
import Theorems.hex_3c.hex_c5.Thm_GroundTheory_PAdicHodge_Laurent_gaussNorm_nonneg
import Theorems.hex_a9.hex_3a.Thm_GroundTheory_PAdicHodge_Laurent_lowIndex_mem
import Theorems.hex_d9.hex_66.Thm_GroundTheory_PAdicHodge_Laurent_ne_zero_of_mem_domSet
import Theorems.hex_24.hex_25.Thm_GroundTheory_PAdicHodge_Laurent_single_zero_one_cmul
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Filter Topology Laurent
set_option linter.unusedSectionVars false
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
open GroundTheory.PAdicHodge.Laurent
variable {r s s' μ q' : ℝ} {n₀ : ℕ} {t : ℤ → K}
namespace GroundTheory.PAdicHodge.Laurent
theorem _root_.solution (hr : 0 < r) (hrs' : r ≤ s') (hs's : s' ≤ s) (hs1 : s < 1)
    (hq' : 0 < q') (hbig : ∀ x : K, 1 < ‖x‖ → 1 ≤ q' * ‖x‖) (hn₀ : q' ≤ s ^ n₀) {y : ℤ → K}
    (hconv : ∀ ρ ∈ Set.Icc r s, ConvergesAt y ρ) (hy : y ≠ 0)
    (hdom : lowIndex y r = highIndex y s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W V : ℤ → K, (∀ ρ, r ≤ ρ → ρ < 1 → ConvergesAt W ρ ∧ ConvergesAt V ρ) ∧
      cmul W V = Pi.single 0 1 ∧
      ∀ ρ ∈ Set.Icc r s', gaussNorm (cmul y V - Pi.single 0 1) ρ ≤ max ((s' / s) ^ n₀) δ := by
  have hrs : r ≤ s := hrs'.trans hs's
  have hr1 : r < 1 := hrs.trans_lt hs1
  have hs0 : 0 < s := hr.trans_le hrs
  set N := lowIndex y r
  have hdomρ := fun ρ (hρ : ρ ∈ Set.Icc r s) =>
    unique_dominant_of_lowIndex_eq_highIndex hr hconv hy hdom hρ
  have hyN : y N ≠ 0 := ne_zero_of_mem_domSet hr (hconv r ⟨le_rfl, hrs⟩) hy
    (lowIndex_mem hr (hconv r ⟨le_rfl, hrs⟩) hy)
  set t := domTail y N
  have ht : ∀ ρ ∈ Set.Icc r s, ConvergesAt t ρ ∧ gaussNorm t ρ < 1 := fun ρ hρ =>
    domTail_spec (hr.trans_le hρ.1) (hconv ρ hρ) hy (hdomρ ρ hρ)
  set μ := max (gaussNorm t r) (gaussNorm t s)
  have hμ1 : μ < 1 := max_lt (ht r ⟨le_rfl, hrs⟩).2 (ht s ⟨hrs, le_rfl⟩).2
  have hμ : ∀ ρ ∈ Set.Icc r s, gaussNorm t ρ ≤ μ := fun ρ hρ =>
    gaussNorm_le_max hr hρ.1 hρ.2 (ht r ⟨le_rfl, hrs⟩).1 (ht s ⟨hrs, le_rfl⟩).1
  have hμ0 : 0 ≤ μ := (gaussNorm_nonneg hr).trans (le_max_left _ _)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ hμ1
  have hj : μ ^ 2 ^ n ≤ δ :=
    (pow_le_pow_of_le_one hμ0 hμ1.le (Nat.lt_two_pow_self).le).trans hn.le
  obtain ⟨W, V, tj, hWV, hWV1, htj, htj', hid⟩ := unitApprox_iter hr hrs' hs's hs1 hq' hbig hn₀
    (fun ρ hρ => (ht ρ hρ).1) hμ hμ1 n
  have d0 : ∀ ρ, ConvergesAt (Pi.single 0 (1 : K)) ρ := fun ρ => convergesAt_single 0 1 ρ
  have hsN : ∀ ρ, ConvergesAt (Pi.single N (y N)) ρ := fun ρ => convergesAt_single N (y N) ρ
  have hsN' : ∀ ρ, ConvergesAt (Pi.single (-N) (y N)⁻¹) ρ :=
    fun ρ => convergesAt_single (-N) (y N)⁻¹ ρ
  have hmono : cmul (Pi.single N (y N)) (Pi.single (-N) (y N)⁻¹) = Pi.single 0 1 := by
    rw [cmul_single_left]
    funext m
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
    by_cases hm : m = 0
    · subst hm; simp [hyN]
    · simp [hm, show m ≠ -N + N by omega]
  refine ⟨cmul (Pi.single N (y N)) W, cmul (Pi.single (-N) (y N)⁻¹) V, fun ρ h h1 =>
    ⟨(hsN ρ).cmul (hr.trans_le h) (hWV ρ h h1).1, (hsN' ρ).cmul (hr.trans_le h) (hWV ρ h h1).2⟩,
    ?_, fun ρ hρ => ?_⟩
  · rw [cmul_rearrange hr (hsN r) (hWV r le_rfl hr1).1 (hsN' r) (hWV r le_rfl hr1).2, hmono,
      hWV1, cmul_single_zero_one]
  · have cW := (hWV r le_rfl hr1).1
    have cV := (hWV r le_rfl hr1).2
    have cj : ConvergesAt (Pi.single 0 1 + tj) r := (d0 r).add hr (htj r ⟨le_rfl, hrs⟩).1
    have ct : ConvergesAt (Pi.single 0 1 + t) r := (d0 r).add hr (ht r ⟨le_rfl, hrs⟩).1
    have e : cmul y (cmul (Pi.single (-N) (y N)⁻¹) V) = Pi.single 0 1 + tj := by
      have ey := eq_single_cmul_domTail hyN
      rw [show cmul y (cmul (Pi.single (-N) (y N)⁻¹) V) = cmul (cmul (Pi.single N (y N))
          (Pi.single 0 1 + t)) (cmul (Pi.single (-N) (y N)⁻¹) V) from
          congrArg (fun x => cmul x (cmul (Pi.single (-N) (y N)⁻¹) V)) ey,
        cmul_rearrange hr (hsN r) ct (hsN' r) cV, hmono, single_zero_one_cmul, hid,
        cmul_assoc hr cW cj cV, cmul_comm (Pi.single 0 1 + tj) V,
        ← cmul_assoc hr cW cV cj, hWV1, single_zero_one_cmul]
    rw [e, add_sub_cancel_left]
    exact htj' ρ hρ |>.trans (max_le_max le_rfl hj)
end GroundTheory.PAdicHodge.Laurent

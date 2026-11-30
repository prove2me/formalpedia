-- Prove2me | solution 1 for LateralTheory.E.FiniteChartSurjPf.FiniteChartSurj_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:46:32.032129+00:00
-- url     : https://prove2.me/submissions/8e7bfd80-538d-4618-bd7c-8bc5ca15892c

import Definitions.hex_02.hex_e7.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts_EtaleSurjectiveChartOfFiniteChartSurj
import Definitions.hex_bf.hex_82.Def_Development_EtaleCohomology_EtaleSheaves_FiniteChartSurjPf
import Theorems.hex_6e.hex_0f.Thm_LateralTheory_E_FiniteChartSurjPf_ker_le
import Theorems.hex_49.hex_95.Thm_LateralTheory_E_FiniteChartSurjPf_P_le
import Theorems.hex_aa.hex_c8.Thm_LateralTheory_E_FiniteChartSurjPf_isUnit_of_mk
import Theorems.hex_0f.hex_5d.Thm_LateralTheory_E_FiniteChartSurjPf_exists_idem
import Theorems.hex_b2.hex_72.Thm_LateralTheory_E_FiniteChartSurjPf_nak
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_a7.hex_c8.Thm_LateralTheory_E_LSurjChartPf_bij_iff
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.FiniteChartSurjPf
open LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.FiniteChartSurjPf
theorem _root_.solution : LateralTheory.E.LSurjChartPf.FiniteChartSurj := by
  intro A _ I hI hid A' _ _ _ φ S hfg r hr hb
  rw [bij_iff] at hb
  have : Module.Finite A S := Module.Finite.iff_fg.mpr hfg
  obtain ⟨e, he, he1, heP⟩ := exists_idem I hid φ S (P_le I φ S r hr hb (ker_le I φ))
  have hN := nak I hI φ S e he heP
  obtain ⟨a₀, ha₀⟩ := hN r
  have hφr : φ r.1 = Ideal.Quotient.mk I a₀ := by
    have h := congrArg (fun x : S => φ x.1) ha₀
    simp only [Subalgebra.coe_mul, map_mul, he1, mul_one, Subalgebra.coe_algebraMap, AlgHom.commutes,
      Ideal.Quotient.algebraMap_eq] at h
    exact h
  have hu₀ : IsUnit a₀ := isUnit_of_mk hI a₀ (hφr ▸ hr)
  refine ⟨e.1 * r.1, by rw [map_mul, he1, one_mul]; exact hr, ?_⟩
  have hg : IsUnit (algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1)) :=
    IsLocalization.Away.algebraMap_isUnit _
  have hue : algebraMap A' (Localization.Away (e.1 * r.1)) e.1 = 1 := by
    have h : IsUnit (algebraMap A' (Localization.Away (e.1 * r.1)) e.1) := by
      rw [map_mul] at hg; exact isUnit_of_mul_isUnit_left hg
    have hi : IsIdempotentElem (algebraMap A' (Localization.Away (e.1 * r.1)) e.1) := by
      show _ * _ = _
      rw [← map_mul]; exact congrArg _ (congrArg Subtype.val he)
    exact (IsIdempotentElem.iff_eq_one_of_isUnit h).mp hi
  have hS : ∀ (s : S) (a : A), s * e = algebraMap A S a * e →
      algebraMap A' (Localization.Away (e.1 * r.1)) s.1 = algebraMap A (Localization.Away (e.1 * r.1)) a := by
    intro s a ha
    have h := congrArg (fun x : S => algebraMap A' (Localization.Away (e.1 * r.1)) x.1) ha
    simp only [Subalgebra.coe_mul, map_mul, hue, mul_one, Subalgebra.coe_algebraMap] at h
    rw [h, ← IsScalarTower.algebraMap_apply]
  have hur : algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1) =
      algebraMap A (Localization.Away (e.1 * r.1)) a₀ := by
    rw [map_mul, hue, one_mul]; exact hS r a₀ ha₀
  obtain ⟨b₀, hb₀⟩ := hu₀.exists_left_inv
  have hw : algebraMap A (Localization.Away (e.1 * r.1)) b₀ *
      algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1) = 1 := by
    rw [hur, ← map_mul, hb₀, map_one]
  intro z
  obtain ⟨⟨x, _, k, rfl⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (e.1 * r.1)) z
  obtain ⟨m, hm⟩ := hb x
  obtain ⟨c, hc⟩ := hN ⟨_, hm⟩
  have hcx : algebraMap A' (Localization.Away (e.1 * r.1)) (r.1 ^ m * x) =
      algebraMap A (Localization.Away (e.1 * r.1)) c := hS _ c hc
  have hrr : algebraMap A' (Localization.Away (e.1 * r.1)) r.1 =
      algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1) := by rw [map_mul, hue, one_mul]
  rw [map_mul, map_pow, hrr] at hcx
  refine ⟨c * b₀ ^ (m + k), ?_⟩
  rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul]
  show _ = _ * algebraMap A' (Localization.Away (e.1 * r.1)) ((e.1 * r.1) ^ k)
  rw [map_mul, map_pow, map_pow (algebraMap A' _)]
  calc algebraMap A' (Localization.Away (e.1 * r.1)) x
      = algebraMap A' (Localization.Away (e.1 * r.1)) x *
        (algebraMap A (Localization.Away (e.1 * r.1)) b₀ *
          algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1)) ^ (m + k) := by
        rw [hw, one_pow, mul_one]
    _ = (algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1) ^ m *
          algebraMap A' (Localization.Away (e.1 * r.1)) x) *
        algebraMap A (Localization.Away (e.1 * r.1)) b₀ ^ (m + k) *
          algebraMap A' (Localization.Away (e.1 * r.1)) (e.1 * r.1) ^ k := by ring
    _ = _ := by rw [hcx]
end LateralTheory.E.FiniteChartSurjPf

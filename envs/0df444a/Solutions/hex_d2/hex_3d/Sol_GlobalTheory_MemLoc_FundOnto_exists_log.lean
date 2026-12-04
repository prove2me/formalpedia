-- Prove2me | solution 1 for GlobalTheory.MemLoc.FundOnto.exists_log
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:07:58.476369+00:00
-- url     : https://prove2.me/submissions/c642ec8c-5c69-4a83-a188-fe3d2385bab0

import Mathlib
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_f5.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusFiltrationEqFontaineXiPow
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_5f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AcrisFrobeniusFontaineTEqMul
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_fc.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLimitOfPowDvdSub
import Definitions.hex_cf.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalMapSurjective
import Theorems.hex_bf.hex_40.Thm_GlobalTheory_MemLoc_FundOnto_exists_lim
import Theorems.hex_54.hex_af.Thm_GlobalTheory_MemLoc_FundOnto_eq_zero_of_dvd
import Theorems.hex_9d.hex_8e.Thm_GlobalTheory_MemLoc_FundOnto_pow_cancel
import Theorems.hex_29.hex_18.Thm_GlobalTheory_MemLoc_FundOnto_step
import Theorems.hex_72.hex_af.Thm_GlobalTheory_MemLoc_FundOnto_iter
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_f7.hex_f9.Thm_GlobalTheory_MemLoc_XiHaus_eq_zero_of_dvd
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open GlobalTheory GlobalTheory.MemLoc GlobalTheory.MemLoc.FundOnto
variable {R O : Type} [CommRing R] [CommRing O] (p : ℕ)
namespace GlobalTheory.MemLoc.FundOnto
theorem _root_.solution [IsAdicComplete (Ideal.span {(p : R)}) R] (tf : ∀ x : R, (p : R) * x = 0 → x = 0)
    (tfO : ∀ x : O, (p : O) * x = 0 → x = 0) (φ : R →+* R) (Θ : R →+* O) (w : R)
    (hu : φ (1 + (p : R) ^ 2 * w) = (1 + (p : R) ^ 2 * w) ^ p) (c : O)
    (hc : Θ (1 + (p : R) ^ 2 * w) = (1 + (p : O) ^ 2 * c) ^ p ^ 2) :
    ∃ y : R, φ y = p * y ∧ (p : O) ^ 3 ∣ Θ y - (p : O) ^ 2 * c := by
  choose W hW _ using iter p w
  have h1 : ∀ n, (p : R) ^ n ∣ W (n + 1) - W n := by
    intro n
    obtain ⟨s, hs⟩ := step p n (W n)
    rw [← hW, ← pow_mul, ← pow_succ, hW, add_right_inj] at hs
    rw [pow_cancel p tf _ _ _ hs]
    exact ⟨p * s, by ring⟩
  have h2 : ∀ n, φ (W n) = p * W (n + 1) := by
    intro n
    apply pow_cancel p tf (n + 2)
    have h := congrArg φ (hW n)
    rw [map_pow, hu, ← pow_mul, ← pow_succ', hW, map_add, map_one, map_mul, map_pow, map_natCast] at h
    linear_combination -h
  obtain ⟨y, hy⟩ := exists_lim p W h1
  refine ⟨y, ?_, ?_⟩
  · rw [← sub_eq_zero]
    refine eq_zero_of_dvd p _ fun n => ?_
    have a := map_dvd φ (hy n)
    rw [map_pow, map_natCast, map_sub, h2] at a
    have b := ((pow_dvd_pow _ (Nat.le_succ n)).trans (hy (n + 1))).mul_left (p : R)
    have := dvd_sub a b
    convert this using 1
    ring
  · obtain ⟨V, hV, e, he⟩ := iter p c 5
    have h := congrArg Θ (hW 3)
    rw [map_pow, hc, ← pow_mul, ← pow_add, hV, map_add, map_one, map_mul, map_pow, map_natCast] at h
    have h3 : Θ (W 3) = (p : O) ^ 2 * V := pow_cancel p tfO 5 _ _ (by linear_combination -h)
    have a := map_dvd Θ (hy 3)
    rw [map_pow, map_natCast, map_sub, h3] at a
    have b : (p : O) ^ 3 ∣ (p : O) ^ 2 * V - (p : O) ^ 2 * c := ⟨e, by rw [← mul_sub, he]; ring⟩
    have := dvd_add a b
    rwa [sub_add_sub_cancel] at this
end GlobalTheory.MemLoc.FundOnto

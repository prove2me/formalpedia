-- Prove2me | solution 1 for GlobalTheory.MemLoc.FundOnto.fundOnto
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:46:58.876121+00:00
-- url     : https://prove2.me/submissions/98fdeadf-e53d-4b6d-8393-db855b85bdfa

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
import Theorems.hex_20.hex_81.Thm_GlobalTheory_MemLoc_FundOnto_exists_eigen
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_51.hex_36.Thm_DeRhamFiltrationNat_Bridge_alg_mem_FilD_nat
import Theorems.hex_ab.hex_29.Thm_GlobalTheory_MemLoc_ActLaws_act_laws
import Theorems.hex_50.hex_cc.Thm_GlobalTheory_MemLoc_BdRField_bdR_isField
import Theorems.hex_38.hex_34.Thm_GlobalTheory_MemLoc_Model_core_isEps
import Theorems.hex_77.hex_50.Thm_GlobalTheory_MemLoc_TPhi_t_phi
import Theorems.hex_79.hex_ab.Thm_GlobalTheory_MemLoc_core_isEps
import Theorems.hex_c3.hex_e9.Thm_GlobalTheory_MemLoc_core_t_unit_fil
import Theorems.hex_d8.hex_7e.Thm_GlobalTheory_MemLoc_filtration_eq_xi_pow
import Theorems.hex_17.hex_f0.Thm_GlobalTheory_MemLoc_thetaD_props
import Theorems.hex_6a.hex_13.Thm_GlobalTheory_RingIface_alg_mem_FilD_nat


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
set_option allowUnsafeReducibility true in
attribute [local irreducible] Per.Acris Per.Bcris
variable (l : ℕ) [hl : Fact l.Prime]
variable {l}
namespace GlobalTheory.MemLoc.FundOnto
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (C : Core l), C.FundOnto := by
  intro l _ C
  have he := core_isEps l C
  obtain ⟨hu, ht1, ht2, -⟩ := core_t_unit_fil l C
  obtain ⟨hfil, -, -, -⟩ := filtration_eq_xi_pow l C.ε he
  obtain ⟨-, hker, hunit, -⟩ := thetaD_props l
  obtain ⟨v, hv⟩ := (hfil 1 _).1 ht1
  rw [pow_one] at hv
  obtain ⟨v', hv'⟩ : ∃ v', v * v' = 1 := by
    refine (hunit v fun h => ht2 ((hfil 2 _).2 ?_)).exists_right_inv
    obtain ⟨z, hz⟩ := (hfil 1 _).1 ((hker v).1 h)
    exact ⟨z, by rw [hv, hz]; ring⟩
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  have hT : algebraMap (Per.BdRp l) (Per.BdR l) (C.j C.t) * C.ι s = 1 := by
    rw [← C.ι_j, ← map_mul, hs, map_one]
  have hφ : (l : Per.Bcris l) * Per.φB l s = s := by
    have := congrArg (Per.φB l) hs
    rw [map_mul, map_one, (ActLaws.act_laws l).2.2.2.2.2.2.2.2.2.2.2.2, TPhi.t_phi l C, map_mul,
      map_natCast] at this
    linear_combination s * this - (l : Per.Bcris l) * Per.φB l s * hs
  obtain ⟨o, o', ho1, ho2, ho3⟩ := exists_eigen C 1
  have key : ∀ (n : ℕ) (y : Per.BdRp l), ∃ b : Per.Bcris l, Per.φB l b = b ∧
      C.ι b - algebraMap (Per.BdRp l) (Per.BdR l) y * C.ι s ^ n ∈ Per.FilD l 0 := by
    intro n
    induction n with
    | zero =>
      intro y
      refine ⟨0, map_zero _, ?_⟩
      have h0 := GlobalTheory.RingIface.alg_mem_FilD_nat l (n := 0) (z := -y) ((hfil 0 _).2 (by
        rw [pow_zero]; exact one_dvd _))
      rw [map_neg, Nat.cast_zero] at h0
      rwa [map_zero, pow_zero, mul_one, zero_sub]
    | succ n ih =>
      intro y
      obtain ⟨a, a', ha1, ha2, ha3⟩ := exists_eigen C (Per.θD l y)
      obtain ⟨z, hz⟩ := (hfil 1 _).1 ((hker (y - a' * o' ^ n)).1 (by
        rw [map_sub, map_mul, map_pow, ha3, ho3, one_pow, mul_one, sub_self]))
      have hz' : y = a' * o' ^ n + C.j C.t * (v' * z) := by
        rw [hv]
        linear_combination hz - aDp l (xi C.ε) * z * hv'
      obtain ⟨b, hb1, hb2⟩ := ih (v' * z)
      refine ⟨b + a * o ^ n * s ^ (n + 1), ?_, ?_⟩
      · rw [map_add, hb1, map_mul, map_mul, map_pow, map_pow, ha1, ho1]
        congr 1
        calc _ = a * o ^ n * ((l : Per.Bcris l) * Per.φB l s) ^ (n + 1) := by ring
          _ = _ := by rw [hφ]
      · convert hb2 using 1
        rw [map_add, map_mul, map_mul, map_pow, map_pow, ha2, ho2]
        conv_lhs => rw [hz']
        rw [map_add, map_mul, map_pow, map_mul (algebraMap (Per.BdRp l) (Per.BdR l)) (C.j C.t)]
        linear_combination (-(algebraMap (Per.BdRp l) (Per.BdR l) (v' * z) * C.ι s ^ n)) * hT
  intro w
  obtain ⟨n, y, hy⟩ := (BdRField.bdR_isField l).2.2.2 C.ε he w
  obtain ⟨b, hb1, hb2⟩ := key n (y * v ^ n)
  refine ⟨b, hb1, ?_⟩
  convert hb2 using 2
  rw [map_mul, ← hy, map_pow]
  rw [hv, map_mul] at hT
  calc w = w * (algebraMap (Per.BdRp l) (Per.BdR l) (aDp l (xi C.ε)) *
        algebraMap (Per.BdRp l) (Per.BdR l) v * C.ι s) ^ n := by rw [hT, one_pow, mul_one]
    _ = _ := by ring
end GlobalTheory.MemLoc.FundOnto

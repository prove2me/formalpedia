-- Prove2me | solution 1 for GlobalTheory.CharVal.charValAtT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:01:12.107687+00:00
-- url     : https://prove2.me/submissions/597cabfa-b30b-46f7-be2a-2c7a5547a290

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_65.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormalFormAtPrime
import Definitions.hex_41.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AbsCharNotUnitary
import Definitions.hex_f9.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSupportedIdele
import Definitions.hex_2b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowLocKMulInf
import Definitions.hex_1b.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RingHomEqOfComapEqUnramifiedDegreeOne
import Definitions.hex_74.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StarDetMulDetMem
import Definitions.hex_67.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVDetLat
import Definitions.hex_f6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormSpanInvol
import Definitions.hex_da.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPowPrincipal
import Definitions.hex_d3.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocCharEqZpowMul
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
import Definitions.hex_a2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsComapPrime
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CharacterValueAtT
import Theorems.hex_68.hex_73.Thm_GlobalTheory_CharVal_val_vp_mul
import Theorems.hex_42.hex_21.Thm_GlobalTheory_CharVal_val_vp_zpow
import Theorems.hex_60.hex_a6.Thm_GlobalTheory_CharVal_val_vp_inv
import Theorems.hex_10.hex_47.Thm_GlobalTheory_CharVal_val_vp_unit
import Theorems.hex_30.hex_dd.Thm_GlobalTheory_CharVal_exists_over
import Theorems.hex_0f.hex_ee.Thm_GlobalTheory_CharVal_splitOver_vT
import Theorems.hex_ba.hex_29.Thm_GlobalTheory_CharVal_chiK_ne_zero
import Theorems.hex_ec.hex_1c.Thm_GlobalTheory_CharVal_chiDet_eq
import Theorems.hex_c9.hex_d5.Thm_GlobalTheory_CharVal_chiDet_ne_zero
import Theorems.hex_f5.hex_f0.Thm_GlobalTheory_CharVal_chiDet_unit
import Theorems.hex_db.hex_f3.Thm_GlobalTheory_CharVal_partBChi
import Theorems.hex_d0.hex_87.Thm_GlobalTheory_CharVal_partA
import Theorems.hex_95.hex_6c.Thm_GlobalTheory_CharVal_muOff_unit
import Theorems.hex_20.hex_dd.Thm_GlobalTheory_CharVal_muOff_ne_zero
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_CharVal_locProd_unit
import Theorems.hex_9a.hex_d0.Thm_GlobalTheory_CharVal_half_N
import Theorems.hex_3c.hex_4b.Thm_GlobalTheory_CharVal_half_N_succ
import Theorems.hex_c2.hex_37.Thm_GlobalTheory_CharVal_muOff_vpLat
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3d.hex_ef.Thm_GlobalTheory_CharVal_Vp_vp_main
import Theorems.hex_f6.hex_73.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CharacterValuation_UnitAt_ne_zero
import Theorems.hex_7b.hex_1b.Thm_GlobalTheory_Mem_Chr_CharModel_exists_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain WithZero
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
namespace GlobalTheory.CharVal
theorem _root_.solution : CharValAtT := by
  intro Z D s χ u hZ hs _ hχ hK
  refine ⟨partA hZ hs hχ hK u, fun w hw => partBChi hs hχ hK u hw, ?_⟩
  intro m0 eta ht sel hsel S mu hT hG cst hc i
  refine ⟨fun w hw => ⟨?_, ?_⟩, ?_⟩
  · have hinv : ∀ (n : ℕ) (N : Submodule (𝓞 Z.X.E) (Sp Z.X.E n)), StdOver (Z.Pr.T u) N →
        ∀ fr : Frs Z.X.E n (rowSG Z.Pr sel mu), w.valuation Z.X.K (muInv Z sel mu cst i.1 N fr) = 1 := by
      intro n N hS fr
      rw [muInv, muInvDet, map_mul, muOff_unit hZ ht hsel i hw hS, locProd_unit hZ ht hsel hT hG hc i hw fr, one_mul]
    refine ⟨fun n N hN hS => ⟨muOff_unit hZ ht hsel i hw hS, fun fr _ => ?_⟩, fun a b N fr N' fr' _ _ hS hS' _ _ => ?_⟩
    · have h1 : w.valuation _ _ = 1 := chiDet_unit hs hχ hK hw hN hS
      refine ⟨hinv n N hS fr, ?_, ?_⟩
      · rw [UnitAt, rho, map_mul, map_zpow₀, h1, hinv n N hS fr, one_zpow, one_mul]
      · rw [UnitAt, rho', map_mul, map_zpow₀, map_inv₀, h1, hinv n N hS fr, one_zpow, inv_one, one_mul]
    · rw [UnitAt, scal, map_mul, map_inv₀, hinv a N hS fr, hinv b N' hS' fr', inv_one, one_mul]
  · intro P hP τ hτ
    have hS := splitOver_vT hZ.fields hZ.primes u hP
    obtain ⟨⟨J, j1, j2⟩, -, -, -, e⟩ := GlobalTheory.CharVal.Vp.vp_main Z.X.E P hS.ne
    have hdet : chiDet s χ (vpLat P) = chiVp s χ P := by rw [chiDet_eq, e, chiVp]
    have hc0 : chiVp s χ P ≠ 0 := chiK_ne_zero hs hχ hK j1 j2
    have hl := locProd_unit hZ ht hsel hT hG hc i hw (n := 1) (fun _ => 1)
    have hl0 := UnitAt.ne_zero hl
    have hm0 : muInv Z sel mu cst i.1 (vpLat P) (fun _ => 1) ≠ 0 := mul_ne_zero (muOff_ne_zero _ _) hl0
    have hm : val_vp w (Z.Pr.T u) (muInv Z sel mu cst i.1 (vpLat P) (fun _ => 1)) =
        (Z.W.row τ).e i * val_vp w (Z.Pr.T u) (chiVp s χ P) := by
      have a := muOff_vpLat hZ ht hsel hT i hw hP τ
      have b := ((partA hZ hs hχ hK u P hP).2.2 w hw τ)
      rw [muInv, muInvDet, val_vp_mul (muOff_ne_zero _ _) hl0, val_vp_unit hl, add_zero]
      rcases hτ with hτ | hτ
      · rw [a.1 hτ, b.1 hτ]; ring
      · rw [a.2 hτ, b.2 hτ]; ring
    rw [rho, rho', hdet]
    refine ⟨mul_ne_zero hm0 (zpow_ne_zero _ hc0), mul_ne_zero (inv_ne_zero hm0) (zpow_ne_zero _ hc0), ?_, ?_⟩
    · rw [val_vp_mul hm0 (zpow_ne_zero _ hc0), val_vp_zpow, hm, Int.cast_neg, half_N, sPrime, sExp']
      ring
    · rw [val_vp_mul (inv_ne_zero hm0) (zpow_ne_zero _ hc0), val_vp_zpow, val_vp_inv, hm, half_N, sPlain, sExp,
        Nat.add_sub_cancel]
      ring
  · intro n N fr hN _
    obtain ⟨w, hw⟩ := exists_over Z.X.K (hZ.primes.T_prime u)
    have h0 := chiDet_ne_zero hs hχ hK hN
    have hm0 : muInv Z sel mu cst i.1 N fr ≠ 0 :=
      mul_ne_zero (muOff_ne_zero _ _) (UnitAt.ne_zero (locProd_unit hZ ht hsel hT hG hc i hw fr))
    refine ⟨h0, ?_⟩
    rw [rho, rho', mul_mul_mul_comm, mul_inv_cancel₀ hm0, one_mul, ← zpow_add₀ h0, half_N_succ]
    congr 1
    push_cast
    ring
end GlobalTheory.CharVal

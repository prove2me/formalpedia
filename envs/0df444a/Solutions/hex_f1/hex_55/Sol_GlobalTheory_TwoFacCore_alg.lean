-- Prove2me | solution 1 for GlobalTheory.TwoFacCore.alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:53:50.822651+00:00
-- url     : https://prove2.me/submissions/a29e77a8-7dfc-4230-b2b3-e1fb27132124

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_3b.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledVacuumStabilizerGaussDecompositionBigCell
import Definitions.hex_41.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInversePreservingAdelicLatticeAtPlaceStatement
import Definitions.hex_37.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowIdempotentAdelicLatticeModPrimeStatement
import Definitions.hex_8f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceZeroAdeleUnitLatticeAtInertPlaceStatement
import Definitions.hex_a9.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSkewCayleyInertPlaceStabilizer
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.TwoFacCore
namespace GlobalTheory.TwoFacCore
theorem _root_.solution {Q : Type*} [CommRing Q] (k ki β b up um h : Q) (N₀ : ℕ) (hK : k * ki = 1) (hb : β * b = 1)
    (h2 : h + h = 1) (hp : (1 + β) * up = 1) (hm : (1 - β) * um = 1)
    (hD : (k + ki + 1 + 1) ^ (2 * (N₀ + 1)) = (k + ki + 1 + 1) ^ (N₀ + 1)) :
    IsUnit (1 + β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1))) ∧ IsUnit (1 - β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1))) ∧
    IsUnit (1 + β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1)) + k * (1 - β * (1 - (k + ki + 1 + 1) ^ (N₀ + 1)))) := by
  set f := k + ki + 1 + 1 with hf
  set F := f ^ (N₀ + 1) with hFdef
  set G := f ^ N₀ with hG
  have hF : f * G = F := by rw [hFdef, hG, pow_succ']
  have hF2 : F ^ 2 = F := by rw [hFdef, ← pow_mul, mul_comm]; exact hD
  have he : (1 - F) ^ 2 = 1 - F := by linear_combination hF2
  refine ⟨isUnit_iff_exists_inv.mpr ⟨1 - up * β * (1 - F), ?_⟩, isUnit_iff_exists_inv.mpr ⟨1 + um * β * (1 - F), ?_⟩, ?_⟩
  · linear_combination (-up * β ^ 2) * he - β * (1 - F) * hp
  · linear_combination (-um * β ^ 2) * he + β * (1 - F) * hm
  set x := -((1 - β) * h * b) * (1 + k) with hx
  set s := ∑ i ∈ Finset.range (2 * (N₀ + 1)), x ^ i with hsdef
  have hs : s * (x - 1) = x ^ (2 * (N₀ + 1)) - 1 := geom_sum_mul x _
  have hn : (1 + k) ^ 2 = k * f := by rw [hf]; linear_combination (-1 : Q) * hK
  have hxp : x ^ (2 * (N₀ + 1)) = ((1 - β) * h * b) ^ (2 * (N₀ + 1)) * (k ^ (N₀ + 1) * F) := by
    rw [hx, neg_mul, Even.neg_pow ⟨N₀ + 1, by ring⟩, mul_pow ((1 - β) * h * b) (1 + k), pow_mul (1 + k), hn, mul_pow k f]
  have hx0 : x ^ (2 * (N₀ + 1)) * (1 - F) = 0 := by
    rw [hxp]; linear_combination (-((1 - β) * h * b) ^ (2 * (N₀ + 1)) * k ^ (N₀ + 1)) * hF2
  have hAA : ((1 + β) + (1 - β) * k) * (h * b * s) = 1 - x ^ (2 * (N₀ + 1)) := by
    rw [hx] at hs ⊢; linear_combination (s * β * b) * h2 + s * hb - hs
  have e1 : (1 + k) * ((1 + k) * ki * G) = F := by
    rw [← hF, hf]; linear_combination (2 + k) * G * hK
  refine isUnit_iff_exists_inv.mpr ⟨(1 + k) * ki * G * F + h * b * s * (1 - F), ?_⟩
  linear_combination F ^ 2 * e1 + (F + 2 - ((1 + k) * (h * b * s) + ((1 + β) + (1 - β) * k) * ((1 + k) * ki * G)) -
    x ^ (2 * (N₀ + 1))) * hF2 + (1 - F) ^ 2 * hAA - hx0
end GlobalTheory.TwoFacCore

-- Prove2me | solution 1 for GlobalTheory.KFormsCmp.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:24:16.676378+00:00
-- url     : https://prove2.me/submissions/637afdab-6016-4df5-93ca-60aa4a07bfe1

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_a8.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_AmbientLatticeAvoidance
import Definitions.hex_e0.hex_ea.Def_Formalism_LocalToGlobal_Columns_DecorationStabilizerTrivialUnipotent
import Definitions.hex_49.hex_75.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecorationLiftStdLatticeReductionStatement
import Definitions.hex_8d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralGlReductionModPrimeStatement
import Definitions.hex_43.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDecorationExtensionAtPrimesStatement
import Definitions.hex_a4.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReductionStatement
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Definitions.hex_7f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharSymMulInvEqOneStatement
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
import Definitions.hex_76.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZeroStatement
import Definitions.hex_50.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDivLatticeQuotient
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_34.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeInterior
import Definitions.hex_aa.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeInterior
import Definitions.hex_cd.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumSupportDivLatticeFinal
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Definitions.hex_80.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StabCardOfStabTie
import Theorems.hex_22.hex_f3.Thm_GlobalTheory_KFormsCmp_mem_std
import Theorems.hex_53.hex_1d.Thm_GlobalTheory_KFormsCmp_reduction_sub
import Theorems.hex_b6.hex_34.Thm_GlobalTheory_KFormsCmp_qOf_ne
import Theorems.hex_8d.hex_9e.Thm_GlobalTheory_KFormsCmp_reduction_absNorm_mul_eq_zero
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
import Theorems.hex_63.hex_90.Thm_GlobalTheory_TopStep_intAt_neg
import Theorems.hex_7d.hex_ca.Thm_GlobalTheory_TopStep_reduction_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.WeightedChainData
noncomputable section
open GlobalTheory GlobalTheory.KFormsCmp
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {P : HeightOneSpectrum (𝓞 E)}
namespace GlobalTheory.KFormsCmp
theorem _root_.solution (hq : ∀ a : E, IntAt P a → redP P a = 0 → IntAt P (a / (qOf P : E))) (k : Sp E n ≃ₗ[E] Sp E n) :
    k ∈ congSub (stdAt E n P).toAddSubgroup (qOf P : E) ↔
      k ∈ GLint E n P ∧ ∀ x ∈ stdAt E n P, redV P (k x) = redV P x := by
  have hq0 : (qOf P : E) ≠ 0 := Nat.cast_ne_zero.2 (qOf_ne P)
  refine and_congr_right fun hk => forall₂_congr fun x hx => ?_
  have hx' : x ∈ stdAt E n P := hx
  have hkx : k x ∈ stdAt E n P := (hk x).2 hx
  show _ ∈ stdAt E n P ↔ _
  rw [mem_std] at hx' hkx ⊢
  constructor
  · intro h
    funext i
    have h1 := reduction_absNorm_mul_eq_zero (h i)
    rw [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hq0, Pi.sub_apply, reduction_sub (hkx i) (hx' i)] at h1
    exact sub_eq_zero.1 h1
  · intro h i
    have h1 : redP P (k x i - x i) = 0 := by
      rw [reduction_sub (hkx i) (hx' i)]
      exact sub_eq_zero.2 (congrFun h i)
    have := hq _ (by rw [sub_eq_add_neg]; exact (hkx i).add (intAt_neg (hx' i))) h1
    rwa [div_eq_inv_mul] at this
end GlobalTheory.KFormsCmp

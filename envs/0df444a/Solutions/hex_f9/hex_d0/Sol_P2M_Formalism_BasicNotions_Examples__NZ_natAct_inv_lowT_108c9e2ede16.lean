-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__NZ_natAct_inv_lowT_108c9e2ede16
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:40.007908+00:00
-- url     : https://prove2.me/submissions/64ee1467-22a5-4e75-aa77-3efbb92a689d

import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Definitions.hex_90.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_TensorLatticeBounds_DataForm
import Definitions.hex_ba.hex_3d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevG
import Theorems.hex_29.hex_d9.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_mul_ff60357e3300
import Theorems.hex_2c.hex_b7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_zpow_c03c006a31a8
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_1a.hex_90.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_inv_e1899a1474fc
import Theorems.hex_e9.hex_0a.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_lowT_af9c5566d8d4
import Theorems.hex_07.hex_00.Thm_P2M_Formalism_BasicNotions_Examples__NZ_subst_lowT_bb00416a86c3
import Theorems.hex_bc.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__NZ_det_lowT_0653c8ed1aac
import Theorems.hex_db.hex_7f.Thm_P2M_Formalism_BasicNotions_Examples__NZ_gPos_inv_det_c8ad1b2c5e02
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)
namespace Formalism.BasicNotions.Examples₂.NZ
theorem _root_.solution (b : Kf) (hb : b ≠ 0) (A : ∀ v, GL (Fin (P.m + 1)) (P.Qq v))
    (hA : ∀ v, LowT (A v : Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v)))
    (hd : ∀ v s a, IsZPow b (P.gPos v s (A v : Matrix _ _ _) a a)) :
    ∃ c : Kf, IsZPow b c ∧ P.natAct A⁻¹ (EV P) = c • EV P := by
  obtain ⟨c, hc, h1⟩ := subst_lowT P b hb (fun v => (A v : Matrix _ _ _)) hA hd
  refine ⟨(∏ v, ∏ s : Fin (P.n' v), (P.gPos v s ((A⁻¹ : ∀ v, GL (Fin (P.m + 1)) (P.Qq v)) v :
      Matrix (Fin (P.m + 1)) (Fin (P.m + 1)) (P.Qq v))).det ^ (-(lamAt (P.lam0 v) s (Fin.last P.m)))) * c,
    IsZPow.mul hb (IsZPow.prod hb _ _ fun v _ => IsZPow.prod hb _ _ fun s _ => ?_) hc, ?_⟩
  · rw [Pi.inv_apply, gPos_inv_det, det_lowT _ (gPos_lowT P v s _ (hA v))]
    exact ((IsZPow.prod hb _ _ fun a _ => hd v s a).inv).zpow _
  · unfold Places.natAct
    rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply]
    have : (fun v s => P.gPos v s (((A⁻¹ : ∀ v, GL _ _) v)⁻¹ : GL (Fin (P.m + 1)) (P.Qq v))) =
        fun v s => P.gPos v s (A v : Matrix _ _ _) := by
      funext v s; rw [Pi.inv_apply, inv_inv]
    rw [this, h1, smul_smul]
end Formalism.BasicNotions.Examples₂.NZ

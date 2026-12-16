-- Prove2me | solution 1 for GlobalTheory.PolFan.CellClass.linearIndependent_pull_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T02:46:43.24066+00:00
-- url     : https://prove2.me/submissions/69a23e18-d7ad-4b3a-99e6-dafa8866c8df

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_ec.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFinRepsProjectiveFinrankLeNumberFieldStatement
import Definitions.hex_35.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorsSmulMemOtherCellConeStatement
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellGeneratorMemConeOfSmulCombinationStatement
import Definitions.hex_f5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosSmulEqOfLinearIndependentConeStatement
import Definitions.hex_89.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimitiveBalancedFormEqOfSameRayStatement
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Theorems.hex_eb.hex_cf.Thm_GlobalTheory_PolFan_CellClass_pull_injective
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.CellClass
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X X₁ : Type} [AddCommGroup X] [Module O X]
  [AddCommGroup X₁] [Module O X₁]
namespace GlobalTheory.PolFan.CellClass
theorem _root_.solution {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X₁} (h : LinearIndependent ℤ γ)
    (e : X ≃ₗ[O] X₁) : LinearIndependent ℤ fun i => pull e.toLinearMap (γ i) :=
  h.map' (pullLin e.toLinearMap) (LinearMap.ker_eq_bot.2 (pull_injective e.surjective))
end GlobalTheory.PolFan.CellClass

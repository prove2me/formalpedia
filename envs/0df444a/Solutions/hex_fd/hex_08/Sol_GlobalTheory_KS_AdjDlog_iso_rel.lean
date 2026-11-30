-- Prove2me | solution 1 for GlobalTheory.KS.AdjDlog.iso_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:07:31.126864+00:00
-- url     : https://prove2.me/submissions/8c7823f4-561d-469c-9bea-7482064dc143

import Mathlib
import Definitions.hex_53.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsInvDer
import Definitions.hex_0c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LeISupInfPreimage
import Definitions.hex_6b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InvariantVectorFieldsAlongGroupHom
import Definitions.hex_58.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ConstThickeningFieldStructure
import Definitions.hex_a9.hex_19.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueInvariantVectorFieldOfTangent
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_0d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CohomologyLogDerivativeAdjointEndomorphisms
import Theorems.hex_3e.hex_9d.Thm_GlobalTheory_KS_AdjDlog_val_res
import Theorems.hex_77.hex_35.Thm_P2M_GlobalTheory_KS_AdjDlog_res_res__9b124e8c7a2e
import Theorems.hex_e6.hex_c2.Thm_GlobalTheory_KS_InvField_aux
import Theorems.hex_ea.hex_7e.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_res_res__b0a8af1c3378
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct ContDiff
open GlobalTheory.KS
noncomputable section
open GlobalTheory GlobalTheory.KS GlobalTheory.KS.AdjDlog
variable {X Y Z : Scheme.{0}}
namespace GlobalTheory.KS.AdjDlog
theorem _root_.solution {L M : LB X} (w : LB.Iso L M) (hw : w.IsGen) (i i' : M.ι) (k k' : L.ι) {O : X.Opens}
    (h₁ : O ≤ M.U i ⊓ M.U i') (h₂ : O ≤ L.U k ⊓ L.U k') :
    rsT (w.s (i, k)).val O * (res h₂ (L.g k k')).val = (res h₁ (M.g i i')).val * rsT (w.s (i', k')).val O := by
  have a : O ≤ M.U i ⊓ L.U k := le_inf (h₁.trans inf_le_left) (h₂.trans inf_le_left)
  have a' : O ≤ M.U i' ⊓ L.U k' := le_inf (h₁.trans inf_le_right) (h₂.trans inf_le_right)
  have aux : ∀ (s : Γ(X, M.U i ⊓ L.U k)ˣ) (s' : Γ(X, M.U i' ⊓ L.U k')ˣ) l₁ l₂,
      res (inf_le_left : M.U i ⊓ L.U k ⊓ (M.U i' ⊓ L.U k') ≤ _) s =
        res l₁ (M.g i i') * (res l₂ (L.g k k'))⁻¹ * res inf_le_right s' →
      res a s = res h₁ (M.g i i') * (res h₂ (L.g k k'))⁻¹ * res a' s' := by
    intro s s' l₁ l₂ h
    have e := congrArg (res (le_inf a a')) h
    rwa [map_mul, map_mul, map_inv, res_res', res_res', res_res', res_res'] at e
  have e := aux _ _ _ _ (hw (i, k) (i', k'))
  have e' : res a (w.s (i, k)) * res h₂ (L.g k k') = res h₁ (M.g i i') * res a' (w.s (i', k')) := by
    refine (congrArg (· * res h₂ (L.g k k')) e).trans ?_
    exact (mul_right_comm _ _ _).trans (congrArg (· * _) (inv_mul_cancel_right _ _))
  have e₂ := congrArg Units.val e'
  exact (congrArg (· * (res h₂ (L.g k k')).val) (val_res a _)).symm.trans
    (e₂.trans (congrArg ((res h₁ (M.g i i')).val * ·) (val_res a' _)))
end GlobalTheory.KS.AdjDlog

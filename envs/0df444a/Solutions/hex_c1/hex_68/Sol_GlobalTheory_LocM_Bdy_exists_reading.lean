-- Prove2me | solution 1 for GlobalTheory.LocM.Bdy.exists_reading
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:46:07.559065+00:00
-- url     : https://prove2.me/submissions/af06c6c7-94b1-4064-98d7-1d10eb66e287

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff
import Theorems.hex_d0.hex_d8.Thm_GlobalTheory_LocM_Bdy_exists_lift
import Theorems.hex_43.hex_6e.Thm_GlobalTheory_LocM_Bdy_psiCls_eq
import Theorems.hex_dd.hex_7c.Thm_GlobalTheory_LocM_Bdy_tauCls_symm
import Theorems.hex_7b.hex_61.Thm_GlobalTheory_LocM_Bdy_tauCls_add
import Theorems.hex_80.hex_1e.Thm_GlobalTheory_LocM_Bdy_tauCls_bal
import Theorems.hex_91.hex_6c.Thm_GlobalTheory_SmoothDescent_exists_lift
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_f1.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWO_exists_lift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
namespace GlobalTheory.LocM.Bdy
theorem _root_.solution [IsIntegrallyClosed R] {O : Type} [Ring O] [StarRing O] [Module O Dg.toPre.X]
    (ρ : Dg.toPre.OAct O) : ∃ t, IsReading Dg O t := by
  obtain ⟨t, h₀, h₁, h₂⟩ := exists_lift (tauCls Dg) (tauCls_add Dg) (tauCls_symm Dg)
  refine ⟨t, h₁, fun a b => h₂ _ _ _ _ (tauCls_symm Dg a b), fun x a b => h₂ _ _ _ _ (tauCls_bal Dg ρ x a b),
    fun a b ra rb rab ha hb hab => ?_⟩
  have h := h₀ a b
  rw [tauCls, psiCls_eq Dg ha, psiCls_eq Dg hb, psiCls_eq Dg hab, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq] at h
  obtain ⟨u, hu⟩ := cls_eq_iff.1 (show ((t a b * toK rb _ * toK ra _ : (FractionRing R)ˣ) : Cls R) = toK rab _ from h)
  refine ⟨u, Eq.trans ?_ hu⟩
  simp only [map_mul, Units.val_mul, toK, Units.val_mk0]
  ring
end GlobalTheory.LocM.Bdy

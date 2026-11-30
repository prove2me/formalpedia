-- Prove2me | solution 1 for GlobalTheory.Serre.IsTensor.ext_tmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:26.8757+00:00
-- url     : https://prove2.me/submissions/f08edfe5-b754-49a2-b62d-529254d6b79c

import Mathlib
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ec.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_DegProd
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_be.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LocallyOfFinitePresentation
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Serre
variable {S : Scheme.{0}}
open GlobalTheory.Serre.IsTensor
variable {O : Type} [CommRing O]
  {G G' G'' H H' H'' : Over S} [GrpObj G] [GrpObj G'] [GrpObj G''] [GrpObj H] [GrpObj H']
  [GrpObj H''] [IsCommMonObj G] [IsCommMonObj G'] [IsCommMonObj G''] [IsCommMonObj H]
  [IsCommMonObj H'] [IsCommMonObj H'']
  {a : OAct O G} {a' : OAct O G'} {a'' : OAct O G''} {b : OAct O H} {b' : OAct O H'}
  {b'' : OAct O H''}
  {M M' M'' : Type} [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T T' : Over S}
variable (h : IsTensor H b G a M)
namespace GlobalTheory.Serre.IsTensor
theorem _root_.solution {h₁ h₂ : IsTensor H b G a M} (e : ∀ m, h₁.tmul m = h₂.tmul m) : h₁ = h₂ := by
  obtain ⟨e₁, n₁⟩ := h₁
  obtain ⟨e₂, n₂⟩ := h₂
  congr 1
  funext T
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun m x ↦ Pts.ext ?_)
  exact ((hom_equiv_tmul ⟨e₁, n₁⟩ m x).trans (by rw [e])).trans
    (hom_equiv_tmul ⟨e₂, n₂⟩ m x).symm
end GlobalTheory.Serre.IsTensor

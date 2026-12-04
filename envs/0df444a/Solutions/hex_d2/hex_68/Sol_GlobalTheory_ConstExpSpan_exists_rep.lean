-- Prove2me | solution 1 for GlobalTheory.ConstExpSpan.exists_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:48.78445+00:00
-- url     : https://prove2.me/submissions/c7bb0ab9-c8d7-4a2c-b7fc-165506597598

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Definitions.hex_d9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowMulEqSumConstantExpansion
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
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan
open GlobalTheory GlobalTheory.ConstExpSpan
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
namespace GlobalTheory.ConstExpSpan
theorem _root_.solution (M : Type) [AddCommGroup M] (j : ℕ) :
    ∃ (C : Type) (rep : C → M), ∀ α, ∃! x, ∃ mu, rep x + j • mu = α := by
  refine ⟨M ⧸ (nsmulAddMonoidHom j : M →+ M).range, Quotient.out, fun α => ⟨QuotientAddGroup.mk α, ?_, ?_⟩⟩
  · obtain ⟨mu, h⟩ := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' (QuotientAddGroup.mk α :
      M ⧸ (nsmulAddMonoidHom j : M →+ M).range))
    exact ⟨mu, by rw [show j • mu = _ from h, add_neg_cancel_left]⟩
  · rintro x ⟨mu, rfl⟩
    exact (QuotientAddGroup.out_eq' x).symm.trans (QuotientAddGroup.eq.2 ⟨mu, (neg_add_cancel_left _ _).symm⟩)
end GlobalTheory.ConstExpSpan

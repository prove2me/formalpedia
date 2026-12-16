-- Prove2me | solution 1 for GlobalTheory.PolFan.StarNewCell.val_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:54:57.249275+00:00
-- url     : https://prove2.me/submissions/b70a135f-fc33-492c-9870-9b37e5a54768

import Mathlib
import Definitions.hex_98.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultCellsAmong
import Definitions.hex_9c.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsBaryStageStart
import Definitions.hex_eb.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfToRealRel
import Definitions.hex_02.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAdmissibleFanOfCellMultOneCMField
import Definitions.hex_a6.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedFormCellMultiplicityPosStatement
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfCellInConeStatement
import Definitions.hex_9b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLinFormCutFaceOfFaceOfConeStatement
import Definitions.hex_ab.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InRealConeGeneratorsOfLinFormEqZeroStatement
import Definitions.hex_54.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqSubfamilyOfFaceSimplicialConePrimitiveStatement
import Definitions.hex_db.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NatCardTorsionQuotSpanDvdOfRangeSubsetStatement
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentConsBalancedFormOfCoordNeZeroStatement
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CellMultiplicityPositiveConeStatement
import Definitions.hex_16.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsRescalePrimitiveLinearIndependentCellStatement
import Definitions.hex_99.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarSubdivisionNewCellMultiplicityLt
import Theorems.hex_a0.hex_1b.Thm_GlobalTheory_PolFan_StarNewCell_val_eq
import Theorems.hex_a9.hex_d5.Thm_GlobalTheory_FormalValue_HasCoords_val_eq
import Theorems.hex_27.hex_82.Thm_GlobalTheory_OneBasis_ShortSum_val_eq
import Theorems.hex_ce.hex_ad.Thm_GlobalTheory_SS_Translates_val_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StarNewCell
variable {X : Type} [AddCommGroup X]
namespace GlobalTheory.PolFan.StarNewCell
theorem _root_.solution (h : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    {β : LinearMap.BilinForm ℤ X} (h0 : ∀ i, 0 ≤ h (γ i)) (hβ : InRCone γ β) : 0 ≤ h β := by
  obtain ⟨c, hc, e⟩ := hβ
  have : (0 : ℝ) ≤ h β := by
    rw [val_eq h e]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by exact_mod_cast h0 i)
  exact_mod_cast this
end GlobalTheory.PolFan.StarNewCell

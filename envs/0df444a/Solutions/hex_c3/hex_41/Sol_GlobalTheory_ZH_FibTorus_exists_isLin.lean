-- Prove2me | solution 1 for GlobalTheory.ZH.FibTorus.exists_isLin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:20.329438+00:00
-- url     : https://prove2.me/submissions/2fa18b26-9384-464f-a6bd-155f4bfb2d7f

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_4a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniqueIsRatio
import Definitions.hex_2c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsClosedImmersionBySectionsOfSpan
import Definitions.hex_fd.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsClosedImmersionAbelianPartBundleStatement
import Definitions.hex_d2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsPartPartSec
import Definitions.hex_30.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfWeightEq
import Definitions.hex_67.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPureWeightSectionNeZeroAtStatement
import Definitions.hex_d3.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPointTranslatePure
import Definitions.hex_00.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasisUniqueMinAndSumsSeparated
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsIsPowGrpSplitTorus
import Definitions.hex_1c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyTorusExtensionOfIsGt
import Definitions.hex_c6.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsTorusActionWeightedCharts
import Theorems.hex_d3.hex_1f.Thm_GlobalTheory_ZH_FibTorus_wt_lin
import Theorems.hex_03.hex_b3.Thm_GlobalTheory_ZH_FibTorus_wt_eq_zero
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_ZH_FibTorus_pure_lin
import Theorems.hex_eb.hex_bd.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_short
import Theorems.hex_a7.hex_ca.Thm_GlobalTheory_ZH_FibTorus_pure_of_cls
import Theorems.hex_a2.hex_dc.Thm_GlobalTheory_SecRatio_existsUnique_isLin
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_23.hex_12.Thm_GlobalTheory_ZH_WtPart_sec_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
attribute [local instance] SplitExt.free SplitExt.finite MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.FibTorus
open GlobalTheory.ZJ
variable {k : Type} [Field k] (Φ : FibPre k)
variable {Φ} {N : ℕ} {q : QuadraticMap ℤ Φ.E.X ℝ} {J : Type} [Fintype J] {cls : J → Φ.E.X}
  {F : J → (Φ.H 1).Sec} (hG : Φ.Good N q cls F) {α : Φ.E.X} (hα : OnlyShort q N α)
include hG hα
namespace GlobalTheory.ZH.FibTorus
theorem _root_.solution {φ : (Φ.H 1).Sec} (hφ : Φ.Pure α φ) :
    ∃ a : J → k, (∀ i, a i ≠ 0 → ∃ n, α = cls i + N • n) ∧ IsLin Φ.G.hom F a φ := by
  obtain ⟨a, ha, hw⟩ := hG.onto α hα.short φ hφ
  obtain ⟨ψ, hψ, -⟩ := SecRatio.existsUnique_isLin Φ.G.hom F a
  refine ⟨a, ha, ?_⟩
  suffices φ = ψ from this ▸ hψ
  refine WtPart.sec_ext Φ _ _ fun β l => ?_
  by_cases hβ : β = α
  · rw [hβ, hw, wt_lin Φ hψ]
  · rw [wt_eq_zero Φ hφ hβ, wt_eq_zero Φ (pure_lin Φ hψ fun i hi => pure_of_cls hG hα (ha i hi)) hβ]
end GlobalTheory.ZH.FibTorus

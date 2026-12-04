-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.good_open_off_centre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T14:46:30.54893+00:00
-- url     : https://prove2.me/submissions/2a9c388b-25e6-4ef9-8adf-0e5ed8bbea00

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_88.hex_3a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_DivisorCoverOfChartLaws
import Theorems.hex_9e.hex_09.Thm_CrystallineSemistableComparison_Onto_coord_transfer2
import Theorems.hex_06.hex_40.Thm_CrystallineSemistableComparison_Onto_off_centre2
import Theorems.hex_5b.hex_e5.Thm_CrystallineSemistableComparison_Onto_divisor_good_off_centre
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_6f.hex_12.Thm_CrystallineSemistableComparison_Pb_coord_res
import Theorems.hex_cd.hex_d8.Thm_CrystallineSemistableComparison_Pb_cov_ex
import Theorems.hex_5a.hex_f9.Thm_GlobalTheory_Retract_appLE_comp_appLE
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
variable {K : Type} [Field K] {W Z Y : Scheme.{0}} {q : Z ⟶ Spec (CommRingCat.of K)} {i : W ⟶ Z} {π : Y ⟶ Z}
  {D : E.LineData Y} {d : ℕ}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution [IsProper q] [Smooth q] (B : Blow q i π D d) (y : Y) (hy : π y ∈ B.U) :
    ∃ (V' : Y.Opens) (σ' : (V' : Scheme.{0}) ⟶ D.Y), y ∈ V' ∧ DGood2 B V' σ' := by
  obtain ⟨Cv⟩ := (cov_ex q).1 inferInstance
  have hz : π y ∈ (⨆ β, Cv.U β) := by rw [Cv.cover]; trivial
  obtain ⟨β, hβ⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
  obtain ⟨_, ⟨A, hAa, rfl⟩, hzA, hAle⟩ := Z.isBasis_affineOpens.exists_subset_of_mem_open
    (show π y ∈ ((Cv.U β ⊓ B.U : Z.Opens) : Set Z) from ⟨hβ, hy⟩) (Cv.U β ⊓ B.U).2
  have hA1 : A ≤ Cv.U β := fun x hx => (hAle hx).1
  have hA2 : A ≤ B.U := fun x hx => (hAle hx).2
  obtain ⟨cA, -⟩ := coord_res (Cv.c β) hA1 hAa
  obtain ⟨hpa, hbij⟩ := off_centre2 B A hA2 hAa
  have hs : (π.app A).hom.comp (strV q A) = strV (π ≫ q) (π ⁻¹ᵁ A) := by
    rw [strV, strV, ← CommRingCat.hom_comp, Category.assoc, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  obtain ⟨cP⟩ := coord_transfer2 cA hpa (π.app A).hom hbij hs
  have hy0 : y ∈ sSup (𝒱D D) := by rw [B.loc]; trivial
  obtain ⟨V0, hV0, hyV0⟩ := TopologicalSpace.Opens.mem_sSup.mp hy0
  obtain ⟨σ0, hσ0⟩ := hV0
  obtain ⟨_, ⟨V', hV'a, rfl⟩, hyV', hV'le⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ ((π ⁻¹ᵁ A ⊓ V0 : Y.Opens) : Set Y) from ⟨hzA, hyV0⟩) (π ⁻¹ᵁ A ⊓ V0).2
  have hV'1 : V' ≤ π ⁻¹ᵁ A := fun x hx => (hV'le hx).1
  have hV'2 : V' ≤ V0 := fun x hx => (hV'le hx).2
  obtain ⟨cV, -⟩ := coord_res cP hV'1 hV'a
  refine ⟨V', Y.homOfLE hV'2 ≫ σ0, hyV', divisor_good_off_centre B V' _ ?_ (fun x hx => hA2 (hV'1 hx)) hV'a _ cV⟩
  rw [Category.assoc, hσ0, Scheme.homOfLE_ι]
end CrystallineSemistableComparison.Onto

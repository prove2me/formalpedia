-- Prove2me | solution 1 for GlobalTheory.SplitReduction.exists_subset_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:26.732561+00:00
-- url     : https://prove2.me/submissions/dd27e566-fba7-42c8-aa2d-bc732d66cbb6

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_9e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtIsGtOfTorusExtension
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_e9.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KbIsAlgClosedAndConj
import Definitions.hex_9f.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteTorusExtensionOfModel
import Definitions.hex_a7.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSemiAbelianModelSplitSpecialFibre
import Theorems.hex_88.hex_91.Thm_GlobalTheory_mem_integralClosure_padicInt_iff
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SplitReduction
open IsLocalRing
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.SplitReduction
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] K]
    (s : Set (GlobalTheory.ZJ.kb p)) (hs : s.Finite) :
    ∃ (K' : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : K ≤ K') (_ : FiniteDimensional ℚ_[p] K'),
      s ⊆ Set.range (residueEmb K') := by
  choose l hl using residue_surjective (R := GlobalTheory.ZJ.OO p)
  let t : Set (PadicAlgCl p) := (fun x => (l x : PadicAlgCl p)) '' s
  haveI : Finite t := (hs.image _).to_subtype
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] t) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨K ⊔ IntermediateField.adjoin ℚ_[p] t, le_sup_left, inferInstance, fun x hx => ?_⟩
  have hm : (l x : PadicAlgCl p) ∈ K ⊔ IntermediateField.adjoin ℚ_[p] t :=
    (le_sup_right : IntermediateField.adjoin ℚ_[p] t ≤ _) (IntermediateField.subset_adjoin _ _ ⟨x, hx, rfl⟩)
  refine ⟨residue _ ⟨⟨_, hm⟩, (mem_integralClosure_padicInt_iff _ _).2
    ((mem_padicAlgCl_valuationSubring_iff_norm_le_one _).1 (l x).2)⟩, ?_⟩
  exact hl x
end GlobalTheory.SplitReduction

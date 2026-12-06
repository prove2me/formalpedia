-- Prove2me | solution 1 for CompanionTheory.Rg.BcB.G3.InertBaseP.exists_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:26:12.282588+00:00
-- url     : https://prove2.me/submissions/68125ec8-829e-4c7f-9d29-62b9d02b11f5

import Definitions.hex_24.hex_ca.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_TensorCompl
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_71.hex_f5.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PInertBase
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT CompanionTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3 CompanionTheory.Rg.BcB.G3.InertBaseP
namespace CompanionTheory.Rg.BcB.G3.InertBaseP
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (y : E)
    (hy : IsCMField.complexConj E y = y) :
    ∃ p : maximalRealSubfield E, algebraMap (maximalRealSubfield E) E p = y := by
  have h := (IsCMField.complexConj_eq_self_iff (K := E) (x := y)).1 hy
  exact ⟨⟨y, h⟩, rfl⟩
end CompanionTheory.Rg.BcB.G3.InertBaseP

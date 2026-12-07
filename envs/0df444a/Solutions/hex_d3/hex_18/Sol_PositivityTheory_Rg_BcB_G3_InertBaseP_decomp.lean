-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.G3.InertBaseP.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:43:57.237669+00:00
-- url     : https://prove2.me/submissions/53dc524f-1e6c-46ce-803f-2769e5d2ac77

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmField
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_48.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOfBasis
import Definitions.hex_26.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PInertBase
import Theorems.hex_79.hex_5d.Thm_PositivityTheory_Rg_BcB_G3_InertBaseP_exists_real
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
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.InertBaseP
namespace PositivityTheory.Rg.BcB.G3.InertBaseP
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] (s : E) (hs : s ≠ 0)
    (hcs : IsCMField.complexConj E s = -s) (x : E) :
    ∃ p q : maximalRealSubfield E, x = algebraMap _ E p + s * algebraMap _ E q := by
  obtain ⟨p, hp⟩ := exists_real E ((x + IsCMField.complexConj E x) / 2) (by
    rw [map_div₀, map_add, IsCMField.complexConj_apply_apply, map_ofNat]; ring)
  obtain ⟨q, hq⟩ := exists_real E ((x - IsCMField.complexConj E x) / (2 * s)) (by
    rw [map_div₀, map_sub, map_mul, IsCMField.complexConj_apply_apply, map_ofNat, hcs]
    field_simp; ring)
  refine ⟨p, q, ?_⟩
  rw [hp, hq]; field_simp; ring
end PositivityTheory.Rg.BcB.G3.InertBaseP

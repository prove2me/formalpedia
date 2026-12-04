-- Prove2me | solution 1 for GlobalTheory.MomT.CosetSum.relIndex_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:23.275652+00:00
-- url     : https://prove2.me/submissions/640b0c6e-edae-41b1-b0ed-e9c842798220

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_35.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDualStatement
import Definitions.hex_d8.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelIndexEqOfSelfDualAlternatingStatement
import Definitions.hex_67.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeylHeisenbergOperatorCalculusRationalStatement
import Definitions.hex_3f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrimeStatement
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_d0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsLiftHalfLatticeRationalStatement
import Definitions.hex_74.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicNumbersPadicPlacesFactsStatement
import Definitions.hex_7c.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AddSubgroupRepsExistenceCardSumStatement
import Definitions.hex_63.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ThetaMovedCosetIndicatorVacuumShapeStatement
import Definitions.hex_f2.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsTranslateRationalPointUnitDenominatorStatement
import Definitions.hex_5a.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MomentsCosetSum
import Theorems.hex_3a.hex_9a.Thm_GlobalTheory_MomT_CosetSum_relIndex_smulLat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
noncomputable section
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.CosetSum
variable {X : Fields} {a b : ℕ}
namespace GlobalTheory.MomT.CosetSum
theorem _root_.solution (r : X.E) (hr : r ≠ 0) (M B : Submodule (𝓞 X.E) (HomE X.E a b)) (h : ∀ y ∈ B, r • y ∈ M)
    (hfin : (smulLat r M).toAddSubgroup.relIndex M.toAddSubgroup ≠ 0) : M.toAddSubgroup.relIndex B.toAddSubgroup ≠ 0 := by
  rw [← relIndex_smulLat r (smulLat r M).toAddSubgroup B M.toAddSubgroup]
  · refine fun h0 => hfin (AddSubgroup.relIndex_eq_zero_of_le_right ?_ h0)
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  · refine fun y _ => ⟨?_, fun hy => ⟨y, hy, rfl⟩⟩
    rintro ⟨m, hm, e⟩
    have : m = y := smul_right_injective _ hr e
    exact this ▸ hm
end GlobalTheory.MomT.CosetSum

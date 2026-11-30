-- Prove2me | solution 1 for GlobalTheory.RunIn.ScalSize.comb_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:05:50.98104+00:00
-- url     : https://prove2.me/submissions/887b4b79-8981-490f-bb85-747b44562ca5

import Mathlib
import Definitions.hex_eb.hex_84.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_SWEqSOf
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_e4.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LatOfLamSt
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RamifiedPrimePowersSizeBounds
import Definitions.hex_90.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaLatticeWeightScalarNeZeroAndLogBoundsStatement
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunScalarsNeZeroAndLogBounded

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.L2.Pj GlobalTheory.RunIn
open GlobalTheory GlobalTheory.RunIn GlobalTheory.RunIn.ScalSize
variable {D : D7} {j : ℕ}
namespace GlobalTheory.RunIn.ScalSize
theorem _root_.solution (B : WeightFamilies.Prov D) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p : ℕ)
    (G wL wF : WeightFamilies.Wt D j) (T : ℕ) :
    (zOwnP D p G : 𝓞 B.KO) * nnW B hinj EX wL ^ T * nnW B hinj EX wF *
      (pPow D (T * c2 D wL + c2 D wF) (T * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF)
        (T * Formalism.MainNotions.DIV.Cons.cHalf wL + Formalism.MainNotions.DIV.Cons.cHalf wF) : 𝓞 B.KO) = comb B hinj EX p G wL wF T := by
  unfold comb sOf pPow
  push_cast
  ring
end GlobalTheory.RunIn.ScalSize

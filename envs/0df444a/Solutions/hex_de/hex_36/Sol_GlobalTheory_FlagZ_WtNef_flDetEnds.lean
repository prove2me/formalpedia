-- Prove2me | solution 1 for GlobalTheory.FlagZ.WtNef.flDetEnds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:38:12.44595+00:00
-- url     : https://prove2.me/submissions/e5d31abd-753c-4181-a81d-cf187401302c

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArithVarHasHhUnique
import Definitions.hex_0a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelExpNonneg
import Definitions.hex_32.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveOfIsometricStatement
import Definitions.hex_b1.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemipositiveNonnegCombinationStatement
import Definitions.hex_96.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticHeightTensorAdditiveOnCurvesStatement
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNefOnFibresStatement
import Definitions.hex_9f.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantNonnegCurveDegreeStatement
import Definitions.hex_96.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDeterminantEndpointsTrivialStatement
import Definitions.hex_8f.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineClassFlagDeterminantExpansionStatement
import Definitions.hex_ef.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLineIsNefOfAntitone
import Theorems.hex_14.hex_86.Thm_GlobalTheory_T_flag_determinant_endpoints_trivial
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CovTop GlobalTheory.FlagZ GlobalTheory.ArInt Formalism.DegreeFormula GlobalTheory.Cartier
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.WtNef
namespace GlobalTheory.FlagZ.WtNef
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (τ : ι),
    (flDet τ 0 : GlobalTheory.HermLB (flStr ι N)).Isometric (GlobalTheory.HermLB.triv _) ∧
    (flDet τ (Fin.last N) : GlobalTheory.HermLB (flStr ι N)).Isometric (GlobalTheory.HermLB.triv _) :=
  @GlobalTheory.T.flag_determinant_endpoints_trivial
end GlobalTheory.FlagZ.WtNef

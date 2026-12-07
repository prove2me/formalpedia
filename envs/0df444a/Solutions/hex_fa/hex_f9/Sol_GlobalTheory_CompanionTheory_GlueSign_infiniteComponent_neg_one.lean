-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GlueSign.infiniteComponent_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:58:52.555915+00:00
-- url     : https://prove2.me/submissions/0e7ba194-417d-4a10-b6bf-eb1f60a8db09

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_06.hex_57.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsRealisesNeOne
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableCpowDiscr
import Definitions.hex_c3.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentIdealRat
import Definitions.hex_f5.hex_f5.Def_GroundTheory_GlobalFields_ClassFieldConsequences_TrivialModulus
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
import Theorems.hex_7e.hex_8d.Thm_GlobalTheory_CompanionTheory_GlueSign_infiniteComponent_apply
import Theorems.hex_5e.hex_03.Thm_GlobalTheory_CompanionTheory_GlueSign_galChar_val
import Theorems.hex_b8.hex_1b.Thm_GlobalTheory_CompanionTheory_GlueSign_infiniteLocalSymbol_neg_one
import Theorems.hex_5a.hex_41.Thm_GroundTheory_Global_HeckeCharacter_infiniteComponent_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GlueSign
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GlobalTheory.CompanionTheory.GlueSign
theorem _root_.solution [IsTotallyComplex K] (w : InfinitePlace ℚ) :
    (((Quadratic.heckeChar K).infiniteComponent w (-1) : Circle) : ℂ) = -1 := by
  rw [infiniteComponent_apply, galChar_val, if_neg (infiniteLocalSymbol_neg_one K w)]
end GlobalTheory.CompanionTheory.GlueSign

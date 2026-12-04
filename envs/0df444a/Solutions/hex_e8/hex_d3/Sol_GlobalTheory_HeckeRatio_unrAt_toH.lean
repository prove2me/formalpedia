-- Prove2me | solution 1 for GlobalTheory.HeckeRatio.unrAt_toH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:45:08.022522+00:00
-- url     : https://prove2.me/submissions/1f05681e-8bdd-41d4-aec2-cbdf74d67225

import Mathlib
import Definitions.hex_e2.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PartialLFunctionCharacter
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_eb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealPosAtOneOfRight
import Definitions.hex_00.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OneSubRePosOfNormLeHalf
import Definitions.hex_e8.hex_82.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmConjugationOnPrimesProperties
import Definitions.hex_c0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmLocalCharacterValueBounded
import Definitions.hex_06.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugateInverse
import Definitions.hex_a2.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugationSymmetry
import Definitions.hex_ec.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterInfinityExponentGroupLaws
import Definitions.hex_06.hex_f6.Def_Formalism_LocalToGlobal_IndefiniteReal_HeckeNonvanishing_InputsHecke
import Definitions.hex_d6.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeRatioPosOfPublished
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRatio
open HeckeCharacterZeroLocus.ThmBIn GlobalTheory.LFun GlobalTheory.HeckeOne GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele GlobalTheory.UnitaryHeckeBaseChange
open Formalism.L2.Host (HChar)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.HeckeRatio
theorem _root_.solution (χ : UnitaryHeckeChar E) (P : HeightOneSpectrum (𝓞 E)) :
    (toH χ).UnrAt P ↔ χ.IsUnramifiedAt P :=
  forall₂_congr fun _ _ => ⟨fun h => Circle.ext (congrArg Units.val h),
    fun h => (congrArg Circle.toUnits h).trans (map_one _)⟩
end GlobalTheory.HeckeRatio

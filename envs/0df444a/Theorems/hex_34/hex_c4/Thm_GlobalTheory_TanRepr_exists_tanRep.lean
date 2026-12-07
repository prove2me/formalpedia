-- Prove2me | Theorems.hex_34.hex_c4.Thm_GlobalTheory_TanRepr_exists_tanRep
-- name    : GlobalTheory.TanRepr.exists_tanRep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:28:57.263271+00:00
-- url     : https://prove2.me/theorems/34c4ad0f-e24a-5aea-a52c-727f663d33b7
-- title:
--   Tan Repr: exists tan Rep
-- statement:
--   The Tan Repr construction uses the exists tan Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentRepresentationSmoothGroupScheme.lean#L211-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTangentRepresentationSmoothGroupScheme.lean#L211-L219

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_35.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HopfLaurent
import Definitions.hex_f0.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactZeroSec
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Definitions.hex_2e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecTrivSqZeroExtIsPushoutStatement
import Definitions.hex_28.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSqZeroPointOfCotangentLinearMapStatement
import Definitions.hex_f4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotangentFormOfSqZeroPointLinearNaturalStatement
import Definitions.hex_90.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SqZeroPointEqOfCotangentFormEqStatement
import Definitions.hex_50.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteProjectiveCotangentGlobalSectionsGroupScheStatement
import Definitions.hex_07.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCotangentFrameSmoothGroupSchemeStatement
import Definitions.hex_e0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTangentRepresentationSmoothGroupScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh GlobalTheory.AbTan
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TanRepr
variable {R : Type} [CommRing R]
open GlobalTheory.SqZeroPt

theorem GlobalTheory.TanRepr.exists_tanRep : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A], Smooth A.hom →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module R W), Module.Finite R W ∧ Module.Projective R W ∧
      Nonempty (TanRep A W) := by sorry

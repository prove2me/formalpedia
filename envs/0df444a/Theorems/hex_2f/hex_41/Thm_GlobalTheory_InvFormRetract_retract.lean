-- Prove2me | Theorems.hex_2f.hex_41.Thm_GlobalTheory_InvFormRetract_retract
-- name    : GlobalTheory.InvFormRetract.retract
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:08:25.400024+00:00
-- url     : https://prove2.me/theorems/2f419931-b44a-5566-94fa-e5ddaf138adb
-- title:
--   Inv Form Retract: retract
-- statement:
--   The Inv Form Retract construction uses the retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionDifferentialsInvariantOneFormsAf.lean#L80-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRetractionDifferentialsInvariantOneFormsAf.lean#L80-L92

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedHomAlgebraMap
import Definitions.hex_20.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlobalOneFormEqZeroOfAffineCoverRestrictionsStatement
import Definitions.hex_88.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorKaehlerEqZeroOfDerivationsVanishStatement
import Definitions.hex_e1.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupLawTranslateDerivationInvariantFormsStatement
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInvariantOneFormsAffineOpenAbelianSchemeEqToStatement
import Definitions.hex_3d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionDifferentialsInvariantOneFormsAf
import Theorems.hex_20.hex_fd.Thm_GlobalTheory_FramePull_IsPull_retract

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory.InvForm
open GlobalTheory GlobalTheory.InvFormRetract

theorem GlobalTheory.InvFormRetract.retract : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∀ U : AffOp A.left, ∃ r : Ω[Sec A.hom U.unop.1⁄R] →ₗ[Sec A.hom U.unop.1] (Sec A.hom U.unop.1 ⊗[R] GlobalTheory.InvForm.InvForm A), ∀ w : GlobalTheory.InvForm.InvForm A, r (evForm A.hom U w.1) = 1 ⊗ₜ w := by sorry

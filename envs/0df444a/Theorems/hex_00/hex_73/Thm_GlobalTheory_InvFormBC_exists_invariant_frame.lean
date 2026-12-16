-- Prove2me | Theorems.hex_00.hex_73.Thm_GlobalTheory_InvFormBC_exists_invariant_frame
-- name    : GlobalTheory.InvFormBC.exists_invariant_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:01:44.407816+00:00
-- url     : https://prove2.me/theorems/00732ac2-9dd8-533c-8851-a0b2820801ae
-- title:
--   Inv Form BC: exists invariant frame
-- statement:
--   The Inv Form BC construction uses the exists invariant frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantOneFormFrameAbelianScheme.lean#L48-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsInvariantOneFormFrameAbelianScheme.lean#L48-L52

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RedHomAlgebraMap
import Definitions.hex_5b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanInvariantOneFormsAffineOpenAbelianSchemeEqToStatement
import Definitions.hex_a6.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRetractionDifferentialsInvariantOneFormsAfStatement
import Definitions.hex_d8.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantOneFormsAbelianSchemeFiniteProjectiveStatement
import Definitions.hex_d1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvariantOneFormFrameAbelianScheme
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.InvFormBC
open GlobalTheory.InvForm

theorem GlobalTheory.InvFormBC.exists_invariant_frame : ∀ (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M) (j : M →ₗ[R] GlobForm A.hom), Module.Finite R M ∧ Module.Projective R M ∧ ∀ U : AffOp A.left, IsBaseChange (Sec A.hom U.unop.1) (evForm A.hom U ∘ₗ j) := by sorry

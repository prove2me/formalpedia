-- Prove2me | Theorems.hex_08.hex_71.Thm_GlobalTheory_Obs_exists_smooth_lift_of_abelian
-- name    : GlobalTheory.Obs.exists_smooth_lift_of_abelian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:31:39.359794+00:00
-- url     : https://prove2.me/theorems/0871806f-33f9-5be3-b1b7-3157975ec55f
-- title:
--   Obs: exists smooth lift of abelian
-- statement:
--   The Obs construction uses the exists smooth lift of abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothLiftAbelianSchemeSquareZero.lean#L21-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothLiftAbelianSchemeSquareZero.lean#L21-L55

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_0e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueIsPullForm
import Definitions.hex_c0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareZeroAugmentedAlgebra
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaEq
import Definitions.hex_36.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchemePresentingSquareZeroSmoothLiftSystem
import Definitions.hex_af.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothLiftOfSquareZeroLiftSystemPresents
import Definitions.hex_72.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySmoothLiftPresystemSquareZeroStatement
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegreeTwoObstructionClassStatement
import Definitions.hex_ef.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeTwoObstructionClassNaturalStatement
import Definitions.hex_0a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctorialLiftsOfObstructionTwoZeroStatement
import Definitions.hex_08.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptySquareZeroSmoothLiftSystemOfIsFunStatement
import Definitions.hex_d4.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothLiftAbelianSchemeSquareZero
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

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

theorem GlobalTheory.Obs.exists_smooth_lift_of_abelian : FormSt → PrimitiveExtendedDegTwoVanish → ∀ (R R₀ : Type) [CommRing R] [CommRing R₀] (I : Ideal R) (hI : I ^ 2 = 0) (π : R →+* R₀) (hπ : Function.Surjective π) (hk : RingHom.ker π = I) (A₀ : Over (Sp R₀)) [GrpObj A₀] (g : ℕ), IsAbelianScheme A₀ → SmoothOfRelativeDimension g A₀.hom → ∃ (X : Over (Sp R)) (i : A₀.left ⟶ X.left), IsPullback i A₀.hom X.hom (spMap π) ∧ Smooth X.hom := by sorry

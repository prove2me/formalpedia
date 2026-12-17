-- Prove2me | Theorems.hex_37.hex_55.Thm_GlobalTheory_KerFlatP_flat_of_finite_rep
-- name    : GlobalTheory.KerFlatP.flat_of_finite_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T00:05:27.143616+00:00
-- url     : https://prove2.me/theorems/37558258-4d2b-5c87-8434-5b7ba0735099
-- title:
--   Ker Flat P: flat of finite rep
-- statement:
--   The Ker Flat P construction uses the flat of finite rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatKernelSymmetricBirigidifiedBundle.lean#L28-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteFlatKernelSymmetricBirigidifiedBundle.lean#L28-L59

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_60.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupScheme
import Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianScheme
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelOfAmpleBundleFiniteFlatOfLaws
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernelStatement
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_3d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialEvaluationsOfMemKernelSymmetricPairStatement
import Definitions.hex_e0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelLiftOneOfAxisTrivialBundleStatement
import Definitions.hex_b3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelDiagonalRestrictionOfSymmetricTrivialStatement
import Definitions.hex_19.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfFiniteRetractOfFiniteFlatStatement
import Definitions.hex_de.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatKernelSymmetricBirigidifiedBundle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerFlatP

theorem GlobalTheory.KerFlatP.flat_of_finite_rep : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] (B : Over (Sp R)) [GrpObj B],
    IsAbelianScheme B → ∀ N : LB B.left, N.IsLB → Out.RelAmple B N → ∀ M : LB B.left, M.IsLB →
    ∀ (H : Over (Sp R)) (j : H ⟶ B), IsClosedImmersion j.left → IsFinite H.hom →
    (∀ (T : Over (Sp R)) (x : T ⟶ B), GlobalTheory.MemKL B M x ↔ ∃ z : T ⟶ H, z ≫ j = x) → Flat H.hom := by sorry

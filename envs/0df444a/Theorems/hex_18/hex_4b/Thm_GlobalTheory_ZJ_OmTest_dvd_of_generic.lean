-- Prove2me | Theorems.hex_18.hex_4b.Thm_GlobalTheory_ZJ_OmTest_dvd_of_generic
-- name    : GlobalTheory.ZJ.OmTest.dvd_of_generic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:32:51.701003+00:00
-- url     : https://prove2.me/theorems/184b2259-26ad-5876-9438-7a62b712a339
-- title:
--   Om Test: dvd of generic
-- statement:
--   The Om Test construction uses the dvd of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L143-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/BaseChangeTestOfSurjectiveMulAbelianVariety.lean#L143-L182

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_9e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsMaximalComapMaximalIdealOO
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_65.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_BaseChangeTestOfSurjectiveMulAbelianVariety
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.OmTest
open TopologicalSpace

theorem GlobalTheory.ZJ.OmTest.dvd_of_generic {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    {K : Type} [Field K] [Algebra V K] [IsFractionRing V K] {H : Scheme.{0}} {f : H ⟶ Spec (.of V)} [Flat f]
    {HK : Scheme.{0}} [IsIntegral HK] {j : HK ⟶ H} {fK : HK ⟶ Spec (.of K)}
    {Hs : Scheme.{0}} [IsIntegral Hs] {i : Hs ⟶ H} {fs : Hs ⟶ Spec (.of (IsLocalRing.ResidueField V))}
    (hK : IsPullback j fK f (Spec.map (CommRingCat.ofHom (algebraMap V K))))
    (hs : IsPullback i fs f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue V))))
    {U : H.Opens} (a b : Γ(H, U)) {x : H} (hx : x ∈ U) (hfx : f x = IsLocalRing.closedPoint V)
    (hb : i (genericPoint Hs) ∈ H.basicOpen b) (h : ∀ y : HK, j y ∈ U → gs j y U b ∣ gs j y U a) :
    gs (𝟙 H) x U b ∣ gs (𝟙 H) x U a := by sorry

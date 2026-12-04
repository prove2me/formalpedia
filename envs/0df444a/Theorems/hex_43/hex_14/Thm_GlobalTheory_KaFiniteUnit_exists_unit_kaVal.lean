-- Prove2me | Theorems.hex_43.hex_14.Thm_GlobalTheory_KaFiniteUnit_exists_unit_kaVal
-- name    : GlobalTheory.KaFiniteUnit.exists_unit_kaVal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:15:58.379133+00:00
-- url     : https://prove2.me/theorems/4314ee69-c449-573c-846a-dbc514701b4b
-- title:
--   Ka Finite Unit: exists unit ka Val
-- statement:
--   The Ka Finite Unit construction uses the exists unit ka Val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/IsUnitKoszulInvariantOfFiniteClosedFibreZeros.lean#L371-L495
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/IsUnitKoszulInvariantOfFiniteClosedFibreZeros.lean#L371-L495

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_81.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubmatrixMulOfVanish
import Definitions.hex_bf.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KosBlockMulKosD
import Definitions.hex_f3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SignInsert
import Definitions.hex_4f.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyInvariantAfterDvrExtension
import Definitions.hex_c5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_TorsSqMap
import Definitions.hex_d1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KaFormHomogeneous
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChangeStatement
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_69.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantBaseChangeStatement
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInvariantFromIntersectionUniqueStatement
import Definitions.hex_88.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsL2ValFieldOrDvrSplitKernelStatement
import Definitions.hex_3a.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_CmpValBaseChangeSimilitudeStatement
import Definitions.hex_94.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DiscriminantEqJacobianCompleteIntersectionDvrStatement
import Definitions.hex_47.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitKoszulInvariantOfFiniteClosedFibreZeros
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KaFiniteUnit

theorem GlobalTheory.KaFiniteUnit.exists_unit_kaVal (laws : Out.Laws) {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {F : Type} [Field F] {f : O →+* F} {x : KeyIn O} {x' : KeyIn F}
    {φ w} {n l l' : ℕ} {al : ℕ → Matrix (Fin 4) (Fin 4) ℤ} (hg : x'.P.g = x.P.g) {s : Fin x.P.g → RR x n}
    {s' : Fin x'.P.g → RR x' n} {d : ℕ} (hd : d = x'.P.g.factorial * n ^ x'.P.g) (z : Fin d → Pt x) {z' : Fin d → Pt x'}
    {ch'} (hO : ∀ m : ℕ, 1 ≤ m → IsUnit (m : O)) (hf : Function.Injective f) (hadm : admitted x.P.g n l l' al)
    (hx : KeyVia x' x f φ w) (hs : ∀ i, SecVia x' x φ w (s' i) (s (i.cast hg)))
    (hfin : {y : x.P.A.left | x.P.A.hom y = IsLocalRing.closedPoint O ∧ ∀ i, y ∉ Out.nonzeroLocus (s i)}.Finite)
    (E : EtZ x' s' z' ch') (hz : ∀ a, (z' a).left ≫ φ = spMap f ≫ (z a).left)
    (hξ : ∀ k, k = l ∨ k = l' → ∀ j ≤ x.P.g, ∃ ξ : (Fin 4 → Fin ((k - j * n) ^ x.P.g)) → Fin 4 → Pt x,
      Function.Injective ξ ∧ ∀ I c, (List.ofFn fun r : Fin 4 => ξ I r ^ al (k - j * n) r c).prod = 1) :
    ∃ u : Oˣ, KaVal x' n l l' al s' (Units.map f.toMonoidHom u) := by sorry

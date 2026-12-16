-- Prove2me | Theorems.hex_0c.hex_de.Thm_GlobalTheory_SiegTh_range_subset_abLocus_of_levelTrait
-- name    : GlobalTheory.SiegTh.range_subset_abLocus_of_levelTrait
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:48:23.853499+00:00
-- url     : https://prove2.me/theorems/0cde0a92-5d21-5307-b4c3-55d23ae2f445
-- title:
--   Sieg Th: range subset ab Locus of level Trait
-- statement:
--   The Sieg Th construction uses the range subset ab Locus of level Trait property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeSubsetAbelianLocusOfLevelTrait.lean#L27-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeSubsetAbelianLocusOfLevelTrait.lean#L27-L65

import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_ae.hex_52.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RangeSubsetAbelianLocusOfGoodReduction
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackEllipticModel
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_65.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueHomExtensionSemiAbelianDvr
import Definitions.hex_70.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfRangeSubset
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianVarietyTorsionCardEqPowProof
import Definitions.hex_ba.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeSubsetAbelianLocusOfLevelTrait
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegTh

theorem GlobalTheory.SiegTh.range_subset_abLocus_of_levelTrait : ∀ (g n : ℕ) (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ) (o Ω : Type) [CommRing o] [Field Ω]
    [Algebra o Ω] [ArithBase o Ω] (β : cycAway n →+* o) (S : ThetaSys o Ω) (ρ : S.Real) (u : Sp S.R ⟶ F.X),
    SysAt F W β S ρ u → ∀ (Y M : RatModel o Ω) (q : Y.Z ⟶ F.X) (U₀ : M.Z.Opens) (EE : M.Lat S.J)
    (Zh : ZHOut ρ M U₀ EE), LevAt F β u Y q → S.Over₀ M U₀ →
    ∀ (V : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] (ξ : Sp V ⟶ M.Z) (τ : Sp V ⟶ Y.Z)
      (κ : Ω →+* FractionRing V), spMap (algebraMap V (FractionRing V)) ≫ ξ = spMap κ ≫ M.pt →
      spMap (algebraMap V (FractionRing V)) ≫ τ = spMap κ ≫ Y.pt → Set.range ξ ⊆ abLocus Zh.G := by sorry

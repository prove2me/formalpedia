-- Prove2me | solution 1 for GlobalTheory.TorsionGenerators.IsGenSystem.down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:33.947836+00:00
-- url     : https://prove2.me/submissions/9745cc15-0b32-4727-9582-16eb92b3d846

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntermediateFieldOfPowEqOne
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPrincipalDimOne
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_TorsionGenerators_exists_weilIs
import Theorems.hex_eb.hex_b3.Thm_GlobalTheory_TorsionGenerators_unitOn_injective
import Theorems.hex_02.hex_9c.Thm_GlobalTheory_TorsionGenerators_extPt_injective
import Theorems.hex_41.hex_c8.Thm_GlobalTheory_TorsionGenerators_weilIs_extPt
import Theorems.hex_d0.hex_d8.Thm_GlobalTheory_TorsionGenerators_exists_torsion_extPt
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_pow_eq_one
import Theorems.hex_90.hex_d1.Thm_GlobalTheory_TorsionGenerators_extPt_eq_one_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_TorsionGenerators_unitsMap_injective
import Theorems.hex_c4.hex_dc.Thm_GlobalTheory_TorsionGenerators_exists_unit_of_pow
import Theorems.hex_85.hex_4c.Thm_GlobalTheory_CommutatorPairing_exists_weilIs
import Theorems.hex_ab.hex_8c.Thm_GlobalTheory_CommutatorPairing_weilIs_unique
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.TorsionGenerators
variable {R : Type} [CommRing R]
variable {O : Type} [CommRing O] (P : Out.PolAV (Sp R)) (a : OAct O P.A) (tr : O → ℤ)
variable {P a tr} {K k : Type} [Field K] [Field k] {t : R →+* K} {t' : R →+* k} {β : K →+* k}
namespace GlobalTheory.TorsionGenerators
namespace IsGenSystem
theorem _root_.solution (hL : Out.Laws) [IsCommMonObj P.A] [IsAlgClosed K] [IsAlgClosed k] [CharZero K]
    (e : β.comp t = t') {ε : ℕ → (Over.mk (spMap t') ⟶ P.A)} {ζ : ℕ → kˣ} (h : IsGenSystem P a tr t' ε ζ) :
    ∃ ε' ζ', IsGenSystem P a tr t ε' ζ' := by
  have h1 : ∀ n, ∃ y, 0 < n → extPt e ≫ y = ε n := fun n => by
    by_cases hn : 0 < n
    · exact (exists_torsion_extPt hL P e hn (h.pow_eq_one hn)).imp fun _ h _ => h
    · exact ⟨1, fun h => absurd h hn⟩
  have h2 : ∀ n, ∃ u : Kˣ, 0 < n → Units.map β.toMonoidHom u = ζ n := fun n => by
    by_cases hn : 0 < n
    · exact (exists_unit_of_pow β hn (h.1 n hn).pow_eq_one).imp fun _ h _ => h
    · exact ⟨1, fun h => absurd h hn⟩
  choose ε' hε using h1
  choose ζ' hζ using h2
  have h3 : ∀ n, 0 < n → ∀ x, x ^ n = 1 ↔ ∃ c : O, x = ε' n ≫ a.act c := fun n hn x => by
    rw [← extPt_eq_one_iff e, comp_pow, (h.2.2 n hn).2.1]
    refine exists_congr fun c => ?_
    rw [← hε n hn, Category.assoc]
    exact ⟨extPt_injective e, fun h => by rw [h]⟩
  refine ⟨ε', ζ', fun n hn => ?_, fun n m hn hm => ⟨?_, ?_⟩, fun n hn => ⟨fun c => ?_, h3 n hn, fun c => ?_⟩⟩
  · exact IsPrimitiveRoot.of_map_of_injective (hζ n hn ▸ h.1 n hn) (unitsMap_injective β)
  · apply unitsMap_injective β
    rw [map_pow, hζ _ (Nat.mul_pos hn hm), hζ n hn, (h.2.1 n m hn hm).1]
  · apply extPt_injective e
    rw [comp_pow, hε _ (Nat.mul_pos hn hm), hε n hn, (h.2.1 n m hn hm).2]
  · rw [← extPt_eq_one_iff e, ← Category.assoc, hε n hn, (h.2.2 n hn).1]
  · obtain ⟨u, hu⟩ := exists_weilIs hL P t ((h3 n hn _).2 ⟨c, rfl⟩)
      ((h3 n hn (ε' n)).2 ⟨1, by rw [a.one, Category.comp_id]⟩)
    have H := weilIs_extPt hL P e hu
    rw [← Category.assoc, hε n hn] at H
    have e' := unitOn_injective
      (CommutatorPairing.weilIs_unique hL.globalFns P.isAb P.isLB H ((h.2.2 n hn).2.2 c))
    rw [← hζ n hn, ← map_zpow] at e'
    rwa [← unitsMap_injective β e']
end IsGenSystem
end GlobalTheory.TorsionGenerators

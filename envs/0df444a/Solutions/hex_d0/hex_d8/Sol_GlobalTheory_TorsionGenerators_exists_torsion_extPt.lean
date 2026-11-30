-- Prove2me | solution 1 for GlobalTheory.TorsionGenerators.exists_torsion_extPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:29:09.108297+00:00
-- url     : https://prove2.me/submissions/a75cd85a-922e-47d8-b501-6bf3717d9c69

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
import Theorems.hex_ba.hex_db.Thm_GlobalTheory_TorsionGenerators_card_torsion
import Theorems.hex_02.hex_9c.Thm_GlobalTheory_TorsionGenerators_extPt_injective
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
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
variable {K k : Type} [Field K] [Field k] {t : R →+* K} {t' : R →+* k} {β : K →+* k}
namespace GlobalTheory.TorsionGenerators
theorem _root_.solution (hL : Out.Laws) (P : Out.PolAV (Sp R)) [IsCommMonObj P.A] [IsAlgClosed K] [IsAlgClosed k]
    [CharZero K] (e : β.comp t = t') {n : ℕ} (hn : 0 < n) {x : Over.mk (spMap t') ⟶ P.A} (hx : x ^ n = 1) :
    ∃ y, extPt e ≫ y = x := by
  have hK : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hk : (n : k) ≠ 0 := by rw [← map_natCast β]; exact (map_ne_zero β).2 hK
  let f : {x : Over.mk (spMap t) ⟶ P.A // x ^ n = 1} → {x : Over.mk (spMap t') ⟶ P.A // x ^ n = 1} :=
    fun y => ⟨extPt e ≫ y.1, by rw [← comp_pow, y.2, comp_one]⟩
  have hf : Function.Injective f := fun a b h => Subtype.ext (extPt_injective e (congrArg Subtype.val h))
  have : Finite {x : Over.mk (spMap t') ⟶ P.A // x ^ n = 1} :=
    Nat.finite_of_card_ne_zero (by rw [card_torsion hL P t' hk]; positivity)
  obtain ⟨y, hy⟩ := (hf.bijective_of_nat_card_le
    (by rw [card_torsion hL P t' hk, card_torsion hL P t hK])).2 ⟨x, hx⟩
  exact ⟨y.1, congrArg Subtype.val hy⟩
end GlobalTheory.TorsionGenerators

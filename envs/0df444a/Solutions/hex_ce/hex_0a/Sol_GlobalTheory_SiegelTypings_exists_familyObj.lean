-- Prove2me | solution 1 for GlobalTheory.SiegelTypings.exists_familyObj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T00:06:33.26062+00:00
-- url     : https://prove2.me/submissions/162f5c22-950e-40f5-97dc-639bf330546f

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_6d.hex_2e.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_SiegelFamilyZetaUnit
import Definitions.hex_c1.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelObjectPullbackExistsAndPrincipal
import Definitions.hex_f5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIdCompCancel
import Definitions.hex_14.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsSharpAndPrim
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_e3.hex_99.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ImportsBis
import Definitions.hex_21.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardTorsionAbelianVariety
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_29.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSymplecticOfTranslFixed
import Theorems.hex_8e.hex_f5.Thm_GlobalTheory_SiegelTypings_lvOf_ofTriple
import Theorems.hex_4e.hex_8c.Thm_GlobalTheory_SiegelTypings_family_iff
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelFamilyZetaUnit GlobalTheory.CechPic GlobalTheory.MatrixBundle GlobalTheory.SiegelPull GlobalTheory.SiegelPullComp GlobalTheory.EighthPower GlobalTheory.ZM
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.SiegelTypings
variable {h M : ℕ} (p : ℕ) {B : Type} [CommRing B] {X : Scheme.{0}} {s : X ⟶ Sp B}
namespace GlobalTheory.SiegelTypings
theorem _root_.solution {ζ : Bˣ} {ζ₀ : B} (e : (ζ : B) = ζ₀) (hp : p ≠ 0) (hM : 2 ≤ M) (hζ : ζ ^ M = 1)
    (hu : IsUnit (M : B)) {A : Over X} [g : GrpObj A] {P : LB (A ⊗ A).left} {lv : Std h M → (𝟙_ (Over X) ⟶ A)}
    (H : FamilyTriple p ζ s A P lv) : ∃ u : SiegPre h M ζ₀ s, FamilyObj p u ∧ (⟨u.A, u.grp, u.P, lvOf u⟩ :
      Σ (A : Over X) (_ : GrpObj A), LB (A ⊗ A).left × (Std h M → (𝟙_ (Over X) ⟶ A))) = ⟨A, g, P, lv⟩ := by
  subst e
  refine ⟨ofTriple (by omega) hζ A P lv H.2.2.2.1 H.2.2.2.2.2.1 H.2.2.2.2.2.2.1, (family_iff p hp hM hζ hu _).2 ?_,
    congrArg (fun l => (⟨A, g, P, l⟩ : Σ (A : Over X) (_ : GrpObj A),
      LB (A ⊗ A).left × (Std h M → (𝟙_ (Over X) ⟶ A)))) (lvOf_ofTriple _ _ _ _ _ _ _ _)⟩
  rw [lvOf_ofTriple]
  exact H
end GlobalTheory.SiegelTypings

-- Prove2me | solution 1 for GlobalTheory.PureTypeModel.map_zero_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:32:03.907666+00:00
-- url     : https://prove2.me/submissions/3dfe1ba7-53b3-465c-92ac-a785afc9d6d7

import Mathlib
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_40.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEquivOfSumEq
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_EqZeroOfOppositeSign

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
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.PureTypeModel
open PureType
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
namespace GlobalTheory.PureTypeModel
theorem _root_.solution {D : Datum H} {R : Type} [CommRing R] {t : SAB H (Sp R)} {B : Over (Sp R)} [GrpObj B]
    {M : LB B.left} {v : epsR R ⟶ B} {L : Submodule (𝓞 E) D.La} {ρ : R} {S : Set L} {φ : L → (B ⟶ t.G)}
    (h : IsHomFamily t B M v L ρ S φ) : φ 0 = 1 ∧ ∀ a, φ (-a) = (φ a)⁻¹ := by
  have h0 : φ 0 = 1 := by
    have e := h.2.1 0 0
    rw [add_zero] at e
    exact left_eq_mul.1 e
  exact ⟨h0, fun a => eq_inv_of_mul_eq_one_left (by rw [← h.2.1, neg_add_cancel, h0])⟩
end GlobalTheory.PureTypeModel

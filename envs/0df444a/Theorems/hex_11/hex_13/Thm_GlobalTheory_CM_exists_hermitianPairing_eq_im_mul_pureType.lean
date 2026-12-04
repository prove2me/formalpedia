-- Prove2me | Theorems.hex_11.hex_13.Thm_GlobalTheory_CM_exists_hermitianPairing_eq_im_mul_pureType
-- name    : GlobalTheory.CM.exists_hermitianPairing_eq_im_mul_pureType
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:46:28.102227+00:00
-- url     : https://prove2.me/theorems/111358a4-3475-575d-95bd-b94d340c099f
-- title:
--   CM: exists hermitian Pairing eq im mul pure Type
-- statement:
--   The CM construction uses the exists hermitian Pairing eq im mul pure Type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmCurveHomFamilyToFibreAtPeriod.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmCurveHomFamilyToFibreAtPeriod.lean#L27-L44

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_2a.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGeneratorStatement
import Definitions.hex_59.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsCMPairingFamilyOfPolarisationDiagonalComplexStatement
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmCurveHomFamilyToFibreAtPeriod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.exists_hermitianPairing_eq_im_mul_pureType {D : Datum H} {g : ℕ} {ty : Fin g → (E →+* ℂ)} {Pe : D.La →+ (Fin g → ℂ)}
    (hP : IsPeriod D ty Pe) {ω : ℂ} {x : D.La} (hx : x ∈ PureType.lat hP (2 * ω - 1)) (h0 : x ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ((D.EF (H.w0 • x) x : ℤ) : ℝ) = ω.im * r := by sorry

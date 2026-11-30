-- Prove2me | solution 1 for GlobalTheory.CM.TenExp.ex_smul_of_isLieComb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:59:10.821126+00:00
-- url     : https://prove2.me/submissions/9bc51439-682a-400d-aa26-a5a1fdea37a7

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_53.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDiagonalCoordinates
import Definitions.hex_bf.hex_28.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsHomFamilyComplex
import Definitions.hex_95.hex_98.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilPairingEqOfIsomorphicCubePairings
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_ca.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHermFormCurve
import Theorems.hex_8b.hex_84.Thm_GlobalTheory_CMCurveTest_isDiff_scaleVec
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_e5.hex_d2.Thm_GlobalTheory_CM_LieChar_isLieComb_one_iff
import Theorems.hex_1e.hex_6e.Thm_GlobalTheory_CM_LieChar_isTangent_comp
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_04.hex_b6.Thm_GlobalTheory_HomLinear_isDiff_comp
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_HomLinear_isTangent_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_TorusTransfer_tangent_bijective
import Theorems.hex_2b.hex_2b.Thm_GlobalTheory_exists_linear_lift_of_isMonHom_polAV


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
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TenExp
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
namespace GlobalTheory.CM.TenExp
theorem _root_.solution (P : Out.PolAV (Sp ℂ)) (u : HolUnif P.A P.L P.g) {v : epsR ℂ ⟶ P.A}
    (hv : IsLieBasis ![v]) (f : P.A ⟶ P.A) [hf : IsMonHom f] {a : ℂ} (ha : IsLieComb ![a] ![v] (v ≫ f)) (z : Fin P.g → ℂ) :
    u.ex (a • z) = u.ex z ≫ f := by
  obtain ⟨h₁, h₂⟩ := TorusTransfer.tangent_bijective u P.smoothDim
  obtain ⟨F, hF⟩ := exists_linear_lift_of_isMonHom_polAV P P P.L P.L u u f hf
  have hv0 : IsTangent v := hv.1 0
  obtain ⟨w, hw, -⟩ := h₁ v hv0
  have key : ∀ c x v', IsTangent v' → u.IsDiff x v' → IsLieComb ![c] ![v] v' → x = c • w := fun c x v' ht hd hc => by
    have e : v' = CMCurveTest.scaleVec c v := Over.OverMorphism.ext ((LieChar.isLieComb_one_iff _ _ _).1 hc)
    exact (h₁ v' ht).unique hd (e ▸ CMCurveTest.isDiff_scaleVec u hw c)
  have hFw := key a _ _ (HomLinear.isTangent_comp f hv0) (HomLinear.isDiff_comp u u f F hF hv0 hw) ha
  obtain ⟨v', ⟨ht, hd⟩, -⟩ := h₂ z
  obtain ⟨c, hc, -⟩ := hv.2 v' ht
  obtain ⟨c, rfl⟩ : ∃ c', c = ![c'] := ⟨c 0, by funext i; fin_cases i; rfl⟩
  rw [← hF, key c z v' ht hd hc, map_smul, hFw, smul_comm]
end GlobalTheory.CM.TenExp

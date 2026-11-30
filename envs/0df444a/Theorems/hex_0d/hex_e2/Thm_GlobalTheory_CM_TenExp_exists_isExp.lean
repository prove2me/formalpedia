-- Prove2me | Theorems.hex_0d.hex_e2.Thm_GlobalTheory_CM_TenExp_exists_isExp
-- name    : GlobalTheory.CM.TenExp.exists_isExp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:34:55.669425+00:00
-- url     : https://prove2.me/theorems/0de24431-e984-5264-94d0-ee2c26917f9a
-- title:
--   Ten Exp: exists is Exp
-- statement:
--   The Ten Exp construction uses the exists is Exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsHermFormCurve.lean#L88-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsHermFormCurve.lean#L88-L141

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
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.TenExp.exists_isExp (T : PAT H (Sp ℂ)) (D : Datum H) (u : HolUnif T.t.G T.t.PP.L T.g)
    {Hm : Matrix (Fin T.g) (Fin T.g) ℂ} (hH : Hm.IsHermitian)
    (hpos : ∀ z : Fin T.g → ℂ, z ≠ 0 → 0 < (hermForm Hm z z).re) (P : D.La →+ (Fin T.g → ℂ))
    (hi : Function.Injective P) (hΛ : ∀ v, v ∈ u.Λ ↔ v ∈ P.range)
    (hE : ∀ a b, (hermForm Hm (P a) (P b)).im = D.EF a b)
    (hW : ∀ (k : ℕ) (a b : D.La) (c : ℂˣ), 0 < k →
      (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (D.EF a b : ℂ) / k) →
      Out.WeilIs T.t.G T.t.PP.L k (u.ex ((k : ℂ)⁻¹ • P a)) (u.ex ((k : ℂ)⁻¹ • P b)) (unitOn c))
    (r : 𝓞 E → Module.End ℂ (Fin T.g → ℂ)) (hr : ∀ s z, u.ex (r s z) = u.ex z ≫ T.t.act.act s)
    (hrP : ∀ s a, r s (P a) = P (s • a)) {g : ℕ} (B : (Fin T.g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)) (ty : Fin g → (E →+* ℂ))
    (hB : ∀ (s : 𝓞 E) v j, B (r s v) j = ty j (s : E) * B v j) :
    ∃ e : (Fin g → ℂ) → (Over.mk (spMap (RingHom.id ℂ)) ⟶ T.t.G),
      IsExp T (RingHom.id ℂ) D ty (B.toAddEquiv.toAddMonoidHom.comp P) e ∧ ∀ z, (e (B z)).left = (u.ex z).left := by sorry

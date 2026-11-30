-- Prove2me | Theorems.hex_0d.hex_04.Thm_GlobalTheory_PrincipalDatum_exists_complexStructure
-- name    : GlobalTheory.PrincipalDatum.exists_complexStructure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:58:14.855901+00:00
-- url     : https://prove2.me/theorems/0d04df26-eaf6-4360-a01e-a1ad24f1aa8d
-- title:
--   Principal Datum: exists complex Structure
-- statement:
--   The Principal Datum construction uses the exists complex Structure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L109-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/PrincipalRootReZeroImSq.lean#L109-L184

import Mathlib
import Definitions.hex_e4.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ToMatrixTrFormBaseChange
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_2c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ReEqZeroAndImSq
import Definitions.hex_57.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PrincipalRootReZeroImSq
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PrincipalDatum
open GlobalTheory.HostModel
variable {E : Type} [Field E] [NumberField E]
variable [IsCMField E]

theorem GlobalTheory.PrincipalDatum.exists_complexStructure (H : Host E) {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
    (ψ : M →ₗ[𝓞 E] 𝓞 E) (hψ : Function.Injective ψ) (hr : Module.finrank ℤ M = Module.finrank ℤ (𝓞 E))
    (EF : LinearMap.BilinForm ℤ M) (adj : ∀ (a : 𝓞 E) x y, EF (a • x) y = EF x (H.bar a • y))
    (c : ℤ) (hc : 0 < (c : ℝ) * H.rt0.im) (hEF : ∀ x y, c * EF (H.rt • x) y = trForm H (ψ x) (ψ y)) :
    ∃ J : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ ⊗[ℤ] M, (∀ x, J (J x) = -x) ∧
    (∀ x y, EF.baseChange ℝ (J x) (J y) = EF.baseChange ℝ x y) ∧
    (∀ x, x ≠ 0 → 0 < EF.baseChange ℝ (J x) x) ∧
    ∀ (a : 𝓞 E) (A : ℝ ⊗[ℤ] M →ₗ[ℝ] ℝ ⊗[ℤ] M) (t : ℂ), (∀ x : M, A (1 ⊗ₜ x) = 1 ⊗ₜ (a • x)) →
      t = ∑ τ ∈ Finset.univ.filter (fun τ : E →+* ℂ => τ (H.rt : E) = H.rt0),
        (((1 : ℕ) : ℂ) * τ (a : E) + ((0 : ℕ) : ℂ) * starRingEnd ℂ (τ (a : E))) →
      J ∘ₗ A = A ∘ₗ J ∧ LinearMap.trace ℝ _ A = 2 * t.re ∧ LinearMap.trace ℝ _ (J ∘ₗ A) = -2 * t.im := by sorry

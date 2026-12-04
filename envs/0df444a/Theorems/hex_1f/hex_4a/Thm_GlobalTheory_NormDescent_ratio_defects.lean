-- Prove2me | Theorems.hex_1f.hex_4a.Thm_GlobalTheory_NormDescent_ratio_defects
-- name    : GlobalTheory.NormDescent.ratio_defects
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:32.124653+00:00
-- url     : https://prove2.me/theorems/1f4a60f2-b461-54c1-ba5f-b9ab802ec53b
-- title:
--   Norm Descent: ratio defects
-- statement:
--   The Norm Descent construction uses the ratio defects property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L271-L319
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldNormalisedDegenerationData.lean#L271-L319

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_95.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRatioDescendsDegenerationPsiFamily
import Definitions.hex_c8.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AdditivePointsDescendFieldExtension
import Definitions.hex_6f.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsNumberFieldTorsionPoints
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_90.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldNormalisedDegenerationData
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NormDescent
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.ArcPull GlobalTheory.TauTwist GlobalTheory.TorusExt
open GlobalTheory.PsiEvenPull (proj)
variable {k K : Type} [Field k] [Field K] (β : k →+* K) (D : DegPre K) (ψ : PsiFam D) (hψ : ∀ χ, (ψ χ).IsGen)
  (u : D.X → (FractionRing K)ˣ) (hu : ∀ χ (z : (TK K).left) J, Good D.P.L z J → val (D.psi χ) (𝟙 _) z J =
      unitAt (A := FractionRing K) (Z := (TK K).left) (𝟙 _) z (u χ) * val (ψ χ) (𝟙 _) z J)
include hu

theorem GlobalTheory.NormDescent.ratio_defects (hG : GlobalFnsSt) (D₀ : DegPre k) (h : IsPullDeg β D₀ (withPsi D ψ hψ)) (hE : D.PsiEven)
    (hB : D.TauBimult) {n : ℕ} (hc : ∀ y, D.c y ^ n = 1) (hκ : ∀ y y', kappa hc y y' = 1)
    (hc₀ : ∀ y, D₀.c y ^ n = 1) :
    (∀ x, ∃ r, u (-x) * (u x)⁻¹ = Units.map (fracMap β.injective).toMonoidHom r) ∧
    (∀ a a' b, ∃ r, polar u (a + a') b * (polar u a b * polar u a' b)⁻¹ = Units.map (fracMap β.injective).toMonoidHom r) ∧
    ∀ a b, ∃ r, polar u (n • a) (n • b) = Units.map (fracMap β.injective).toMonoidHom r := by sorry

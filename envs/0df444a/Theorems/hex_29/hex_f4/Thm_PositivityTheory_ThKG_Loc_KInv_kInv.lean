-- Prove2me | Theorems.hex_29.hex_f4.Thm_PositivityTheory_ThKG_Loc_KInv_kInv
-- name    : PositivityTheory.ThKG.Loc.KInv.kInv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:59:19.913714+00:00
-- url     : https://prove2.me/theorems/29f4a658-3bc2-5364-9254-8812f5d9a3e3
-- title:
--   KInv: k Inv
-- statement:
--   The KInv construction uses the k Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/KAtCompact.lean#L253-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/UnramifiedCohomology/KAtCompact.lean#L253-L330

import Definitions.hex_de.hex_0a.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_Lint
import Definitions.hex_7b.hex_bc.Def_Development_WeilBound_ThetaLifts_SmallCones_FcCols
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_f1.hex_20.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_EvFinIdemSelf
import Definitions.hex_d3.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Kcompact
import Definitions.hex_0e.hex_4b.Def_Development_WeilBound_ThetaLifts_LocalTheory_UnramifiedCohomology_KAtCompact
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.KInv
open scoped TensorProduct NNReal ENNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK PositivityTheory.ThKCT PositivityTheory.ThKCT.Unf PositivityTheory.ThKG.Loc.Cone
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
attribute [local instance] PositivityTheory.ThK.kc_ring PositivityTheory.ThK.adele_t2Space PositivityTheory.ThK.kc_smul
variable {B : Base F E} {n n₁ : ℕ} {Y : Spc F E n} {Y₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ r s : ℕ}
set_option maxHeartbeats 800000

theorem PositivityTheory.ThKG.Loc.KInv.kInv (hB : B.IsGood σ) (hY : Y.IsHerm σ B r s) (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) {K : Subgroup (UA σ Y.J)}
    (hK : IsStab B K) (hI : Iwa H K) (v : Pl F) (μ : Measure (kAt K (evFin F v))) [μ.IsHaarMeasure] {f : UA σ Y.J → ℂ}
    (hf : ContinuousOn f (UAt σ Y (evFin F v)))
    (hP : ∀ u ∈ unip σ Y H, u ∈ UAt σ Y (evFin F v) → ∀ t g₁ m, IsLevi (W₁ := Y₁) H t g₁ m → m ∈ UAt σ Y (evFin F v) →
      g₁ ∈ UAt σ Y₁ (evFin F v) → At (evFin F v) (t.1 - 1) →
      ∀ x ∈ UAt σ Y (evFin F v), f (u * m * x) = ((absE F E t ^ (n₁ + 1) : ℝ≥0) : ℝ) * f x)
    {g : UA σ Y.J} (hg : g ∈ UAt σ Y (evFin F v)) : ∫ k, f (k.1 * g) ∂μ = ∫ k, f k.1 ∂μ := by sorry

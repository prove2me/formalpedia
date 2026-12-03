-- Prove2me | Theorems.hex_38.hex_2e.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_fn
-- name    : GlobalTheory.MatchCoord.MeetsOpens.exists_fn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T07:50:17.576442+00:00
-- url     : https://prove2.me/theorems/382e8bfa-731d-52b9-b33c-6ea0b59cedb1
-- title:
--   Meets Opens: exists fn
-- statement:
--   The Meets Opens construction uses the exists fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L118-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean#L118-L139

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}

theorem GlobalTheory.MatchCoord.MeetsOpens.exists_fn [IsReduced X] (hx : MeetsOpens x) (W : X.Opens) (v : J → F) {K : Type}
    (a b : K → Γ(X, W)) (hb : ∀ y ∈ W, ∃ k, y ∈ X.basicOpen (b k))
    (h : ∀ j k, ⊤ ≤ x j ⁻¹ᵁ W → valF (x j) W (a k) = v j * valF (x j) W (b k)) :
    ∃ w : Γ(X, W), ∀ j, ⊤ ≤ x j ⁻¹ᵁ W → valF (x j) W w = v j := by sorry

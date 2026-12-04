-- Prove2me | Theorems.hex_3e.hex_68.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_side_one
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.side_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:13:48.296741+00:00
-- url     : https://prove2.me/theorems/3e68666e-e901-5737-84db-24e45e137586
-- title:
--   Cayley Transform Darboux: side one
-- statement:
--   The Cayley Transform Darboux construction uses the side one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L54-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L54-L156

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.side_one {La : Ix r s → ℚ} {T : Type} [AddCommGroup T] [Module ℂ T] {act : Mat r s →ₗ[ℂ] Module.End ℂ T}
    (h : Side La T act) : ∃ f : T, HwK (units act) La f ∧ genG act (Submodule.span ℂ {f}) = ⊤ ∧
      ∀ (M : Type) [AddCommGroup M] [Module ℂ M] (act' : Mat r s →ₗ[ℂ] Module.End ℂ M), IsLie act' →
        ∀ (J : Type) [Fintype J] (φ : J → T →ₗ[ℂ] M) (x : J → T), (∀ i Y y, φ i (act Y y) = act' Y (φ i y)) →
          HwK (units act') La (∑ i, φ i (x i)) → ∃ c : J → ℂ, ∑ i, φ i (x i) = ∑ i, c i • φ i f := by sorry

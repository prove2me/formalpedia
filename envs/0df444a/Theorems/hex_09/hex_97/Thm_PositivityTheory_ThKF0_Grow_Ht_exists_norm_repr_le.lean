-- Prove2me | Theorems.hex_09.hex_97.Thm_PositivityTheory_ThKF0_Grow_Ht_exists_norm_repr_le
-- name    : PositivityTheory.ThKF0.Grow.Ht.exists_norm_repr_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:14:06.27925+00:00
-- url     : https://prove2.me/theorems/0997eacd-2e30-54c0-a2df-a1db38659e72
-- title:
--   Ht: exists norm repr le
-- statement:
--   The Ht construction uses the exists norm repr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L136-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowHt.lean#L136-L161

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Theorems.hex_8e.hex_84.Thm_GlobalTheory_AdelicU_HeightProper_exists_norm_repr_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Ht
open scoped Matrix NNReal ENNReal Classical TensorProduct
open NumberField IsDedekindDomain Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F]
variable {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E]

theorem PositivityTheory.ThKF0.Grow.Ht.exists_norm_repr_le {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι F E)
    (w : InfinitePlace F) (i : ι) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (c : ℝ) (y : w.Completion ⊗[F] E),
      (∀ τ : EmbOver E w, ‖infEmb τ y‖ ≤ c) →
      ‖(Algebra.TensorProduct.basis w.Completion b.traceDual).repr y i‖ ≤ B * c := by sorry

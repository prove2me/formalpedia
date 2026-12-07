-- Prove2me | Theorems.hex_2f.hex_ef.Thm_GlobalTheory_ThK_IntV_HypRatPt_exists_unip_rat_coA_hyp
-- name    : GlobalTheory.ThK.IntV.HypRatPt.exists_unip_rat_coA_hyp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:53:05.905656+00:00
-- url     : https://prove2.me/theorems/2fef5ef5-e6e9-57fb-9d45-5aea4e64a867
-- title:
--   Hyp Rat Pt: exists unip rat co A hyp
-- statement:
--   The Hyp Rat Pt construction uses the exists unip rat co A hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalUnipotentCoordinate.lean#L64-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalUnipotentCoordinate.lean#L64-L132

import Mathlib
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAutSub
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_bd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsHypPl
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
import Definitions.hex_9e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalUnipotentCoordinate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.IntV GlobalTheory.ThK.IntV.HypRatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
open GlobalTheory.ThK.UnipDom.RatPt

theorem GlobalTheory.ThK.IntV.HypRatPt.exists_unip_rat_coA_hyp : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n n₁ : ℕ} (Y : Spc F E n) (Y₁ : Spc F E n₁) (H : Plane E n n₁), IsCMExt F E σ → GlobalTheory.ThK.IntV.IsHypPl σ Y Y₁ H → ∀ α : Fin n₁ → E, ∃ γ ∈ unip σ Y H, γ ∈ ratU σ Y.J ∧ coA σ Y.J H γ = fun j => inclR (F := F) (AF F) (α j) := by sorry

-- Prove2me | Theorems.hex_2f.hex_0b.Thm_PositivityTheory_ThKG_Loc_cone_sum
-- name    : PositivityTheory.ThKG.Loc.cone_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:22:18.54139+00:00
-- url     : https://prove2.me/theorems/2f0b0ebc-aa38-5370-8041-380b7ca3836a
-- title:
--   Loc: cone sum
-- statement:
--   The Loc construction uses the cone sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/StepFacEq.lean#L64-L74

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {B : Base F E}

theorem PositivityTheory.ThKG.Loc.cone_sum {κ κ' ι : Type} [Fintype κ] [Fintype ι] {c : ((κ → AF F) → ℂ) → (κ' → AF F) → ℂ}
    (h : ∀ Φ ∈ schA F κ, ∀ Ψ ∈ schA F κ, ∀ a : ℂ, c (Φ + a • Ψ) = c Φ + a • c Ψ) (Φ : ι → (κ → AF F) → ℂ) (hΦ : ∀ i, Φ i ∈ schA F κ) :
    c (∑ i, Φ i) = ∑ i, c (Φ i) := by sorry

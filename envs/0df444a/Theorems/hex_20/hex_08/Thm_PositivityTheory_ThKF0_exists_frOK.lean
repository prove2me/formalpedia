-- Prove2me | Theorems.hex_20.hex_08.Thm_PositivityTheory_ThKF0_exists_frOK
-- name    : PositivityTheory.ThKF0.exists_frOK
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:23:22.138112+00:00
-- url     : https://prove2.me/theorems/200812ad-cfa0-5516-9355-bc47a5833d34
-- title:
--   Th KF0: exists fr OK
-- statement:
--   The Th KF0 construction uses the exists fr OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L72-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvFrame.lean#L72-L101

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}

theorem PositivityTheory.ThKF0.exists_frOK (hB : B.IsGood σ) {m m₁ i₀ i₁ : ℕ} {Y : Spc F E m} {Y₁ : Spc F E m₁} {H : Plane E m m₁}
    (hH : H.IsAdapted σ B Y Y₁ i₀ i₁) (hL : Y.L.IsLattice E) {η : ℤ} (hη : η * η = 1)
    (hJ : ∀ i j, σ (Y.J j i) = η * Y.J i j) : ∃ Q, FrOK σ Y Y₁ H η Q := by sorry

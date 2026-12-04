-- Prove2me | Theorems.hex_14.hex_28.Thm_PositivityTheory_ThKEnd_Orth_gen_cont
-- name    : PositivityTheory.ThKEnd.Orth.gen_cont
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:22.805688+00:00
-- url     : https://prove2.me/theorems/1428970e-4705-5e97-a2f0-6f25b16b670d
-- title:
--   Orth: gen cont
-- statement:
--   The Orth construction uses the gen cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/EigenvalueEndgame/OrthogonalDecomposition/RapidBound.lean#L24-L32

import Definitions.hex_e2.hex_c9.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_HodgeTateFromSandwich
import Definitions.hex_f3.hex_6f.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ThickFrames
import Definitions.hex_72.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_OrthogonalDecomposition_RapidBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Orth
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.Dbl
open PositivityTheory.ThKEst
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} {M : Model σ X W} {χX χW : Chr F E} {om : Rep σ X W}
  {r s r' s' : ℕ}
variable {G H : Type} [TopologicalSpace G] [TopologicalSpace H] [SecondCountableTopology G] [MeasurableSpace H] [BorelSpace H]
  {ν : Measure H} [IsFiniteMeasure ν] {k : G × H → ℂ}

theorem PositivityTheory.ThKEnd.Orth.gen_cont [LocallyCompactSpace G] (hk : Continuous k)
    (hb : ∀ Ω, IsCompact Ω → ∃ K : ℝ, ∀ g ∈ Ω, ∀ h, ‖k (g, h)‖ ≤ K) : Continuous fun g => ∫ h, k (g, h) ∂ν := by sorry

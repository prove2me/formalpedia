-- Prove2me | Theorems.hex_13.hex_67.Thm_GlobalTheory_ThK_Dbl_contAt_of_sphere
-- name    : GlobalTheory.ThK.Dbl.contAt_of_sphere
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T21:17:33.80298+00:00
-- url     : https://prove2.me/theorems/1367a77b-fe26-5db6-8c6d-eb73404fbce9
-- title:
--   Dbl: cont At of sphere
-- statement:
--   The Dbl construction uses the cont At of sphere property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SWFull.lean#L28-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SWFull.lean#L28-L48

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_1a.hex_d7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SWFull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}

theorem GlobalTheory.ThK.Dbl.contAt_of_sphere {X : Type} [TopologicalSpace X] {g : ℂ → X → ℂ} {s₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hd : ∀ x, DiffContOnCl ℂ (g · x) (Metric.ball s₀ ρ))
    (hc : ContinuousOn (fun y : ℂ × X => g y.1 y.2) (Metric.sphere s₀ ρ ×ˢ Set.univ)) (x₀ : X) :
    ContinuousAt (fun y : ℂ × X => g y.1 y.2) (s₀, x₀) := by sorry

-- Prove2me | Theorems.hex_48.hex_87.Thm_PositivityTheory_ThKF0_Grow_schr_line
-- name    : PositivityTheory.ThKF0.Grow.schr_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:13:37.794585+00:00
-- url     : https://prove2.me/theorems/4887edda-9ee6-5103-8246-51dca4a6a9ee
-- title:
--   Grow: schr line
-- statement:
--   The Grow construction uses the schr line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowLine.lean#L199-L217
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/GrowLine.lean#L199-L217

import Definitions.hex_70.hex_ea.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowDef
import Definitions.hex_b9.hex_83.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Grow
open scoped Matrix NNReal ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open scoped Classical

theorem PositivityTheory.ThKF0.Grow.schr_line (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ) (a b : κ → AF F) (ha : At (evI F) a) (hb : At (evI F) b)
    (f : SInf F κ) (g : (κ → Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) → ℂ) (x : κ → AF F) (t : ℝ) :
    schr ψ (realAd F t • a, realAd F t • b) (pureA F f g) x =
      lineFn f (fun i => evI F (a i)) (linForm fun i => evI F (b i))
        (Algebra.trace ℝ (mixedEmbedding.mixedSpace F) (evI F ⅟(2 : AF F) * ∑ i, evI F (a i) * evI F (b i)))
        (fun i => evI F (x i)) t * g (fun i => (x i).2) := by sorry

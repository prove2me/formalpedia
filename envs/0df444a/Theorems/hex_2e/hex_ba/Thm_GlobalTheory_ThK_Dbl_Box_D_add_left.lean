-- Prove2me | Theorems.hex_2e.hex_ba.Thm_GlobalTheory_ThK_Dbl_Box_D_add_left
-- name    : GlobalTheory.ThK.Dbl.Box.D_add_left
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:25:08.316912+00:00
-- url     : https://prove2.me/theorems/2ebab105-f78e-5c44-a2f8-3a5a33849083
-- title:
--   Box: D add left
-- statement:
--   The Box construction uses the D add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/BoxFinB.lean#L49-L50

import Mathlib
import Definitions.hex_93.hex_b2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinA
import Definitions.hex_17.hex_fa.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BoxFinB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Box
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl.Dense
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ] {ψ : AddChar (AF F) ℂ}

theorem GlobalTheory.ThK.Dbl.Box.D_add_left (w w') (Φ : (κ → AF F) → ℂ) : D (w + w') Φ = D w Φ + D w' Φ := by sorry

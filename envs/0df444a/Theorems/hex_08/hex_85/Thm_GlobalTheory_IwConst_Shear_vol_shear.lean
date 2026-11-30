-- Prove2me | Theorems.hex_08.hex_85.Thm_GlobalTheory_IwConst_Shear_vol_shear
-- name    : GlobalTheory.IwConst.Shear.vol_shear
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:04:49.904133+00:00
-- url     : https://prove2.me/theorems/08855bb4-e69d-5f39-af05-42a4831e64f9
-- title:
--   Shear: vol shear
-- statement:
--   The Shear construction uses the vol shear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L74-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolumeShearedBalls.lean#L74-L82

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_2d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolumeShearedBalls
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
noncomputable section
open GlobalTheory GlobalTheory.IwConst GlobalTheory.IwConst.Shear

theorem GlobalTheory.IwConst.Shear.vol_shear {G Z : Type} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableSpace Z]
    (μ : Measure G) [μ.IsAddRightInvariant] [SFinite μ] (ν : Measure Z) [SFinite ν] (f : Z → G)
    (hf : Measurable f) (s : Set (G × Z)) (hs : MeasurableSet s) :
    (μ.prod ν) {p | (p.1 + f p.2, p.2) ∈ s} = (μ.prod ν) s := by sorry

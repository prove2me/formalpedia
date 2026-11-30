-- Prove2me | Theorems.hex_17.hex_52.Thm_GlobalTheory_DSSU_not_isHCS_trivial_split
-- name    : GlobalTheory.DSSU.not_isHCS_trivial_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:28:53.522134+00:00
-- url     : https://prove2.me/theorems/1752f65b-8e80-5ddd-9bd3-02c232f8a72f
-- title:
--   DSSU: not is HCS trivial split
-- statement:
--   The DSSU construction uses the not is HCS trivial split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L318-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsIsHaarMeasureSUJ.lean#L318-L323

import Mathlib
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_0c.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeLocGrowthA
import Definitions.hex_67.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsIsHaarMeasureSUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ContDiff
noncomputable section
open GlobalTheory GlobalTheory.DSSU
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
attribute [instance] Fam.nacg Fam.ips

theorem GlobalTheory.DSSU.not_isHCS_trivial_split :
    ¬ IsHCS ![true, false] ![1 / 2, -1 / 2] (fun _ : Matrix (Fin 2) (Fin 2) ℂ => (1 : ℂ →L[ℂ] ℂ)) := by sorry

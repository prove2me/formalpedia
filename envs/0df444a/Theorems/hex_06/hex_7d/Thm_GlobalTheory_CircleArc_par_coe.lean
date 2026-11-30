-- Prove2me | Theorems.hex_06.hex_7d.Thm_GlobalTheory_CircleArc_par_coe
-- name    : GlobalTheory.CircleArc.par_coe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:14:43.046897+00:00
-- url     : https://prove2.me/theorems/067d059c-d17a-5e2c-8499-6f3d83a01dcb
-- title:
--   Circle Arc: par coe
-- statement:
--   The Circle Arc construction uses the par coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/RotationInvariantMeasureUnitCircleArc.lean#L21-L22

import Mathlib
import Definitions.hex_20.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlkExt
import Definitions.hex_d3.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RotationInvariantMeasureUnitCircleArc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Tube
open scoped InnerProductSpace ENNReal ComplexConjugate NNReal
noncomputable section
open GlobalTheory GlobalTheory.CircleArc
attribute [local instance] GlobalTheory.CircleArc.factTwoPiPos

theorem GlobalTheory.CircleArc.par_coe (s : ℝ) : par (s : AddCircle (2 * Real.pi)) = Complex.exp (s * Complex.I) := by sorry

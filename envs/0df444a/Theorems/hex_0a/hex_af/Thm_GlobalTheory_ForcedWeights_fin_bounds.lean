-- Prove2me | Theorems.hex_0a.hex_af.Thm_GlobalTheory_ForcedWeights_fin_bounds
-- name    : GlobalTheory.ForcedWeights.fin_bounds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:17:35.772514+00:00
-- url     : https://prove2.me/theorems/0aaf51bb-ff77-56f8-a1f5-588269b3e6db
-- title:
--   Forced Weights: fin bounds
-- statement:
--   The Forced Weights construction uses the fin bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HcParameterEAddHalfShiftLeBSucc.lean#L78-L79

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_9d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamGeoEqFormula
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ForcedWeights
variable {R : Ranks} (P : HCParam R)

theorem GlobalTheory.ForcedWeights.fin_bounds (a : Fin R.t) : (0 : ℚ) ≤ ((a : ℕ) : ℚ) ∧ ((a : ℕ) : ℚ) + 1 ≤ R.t := by sorry

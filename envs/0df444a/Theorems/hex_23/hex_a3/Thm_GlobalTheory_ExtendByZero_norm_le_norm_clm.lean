-- Prove2me | Theorems.hex_23.hex_a3.Thm_GlobalTheory_ExtendByZero_norm_le_norm_clm
-- name    : GlobalTheory.ExtendByZero.norm_le_norm_clm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T01:50:34.822207+00:00
-- url     : https://prove2.me/theorems/23a37359-7240-570f-b361-58ee36e35b28
-- title:
--   Extend By Zero: norm le norm clm
-- statement:
--   The Extend By Zero construction uses the norm le norm clm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRestrictionExtendByZero.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRestrictionExtendByZero.lean#L43-L47

import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ExtendByZero
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {κ₁ κ : Type} [Fintype κ₁] [Fintype κ]

theorem GlobalTheory.ExtendByZero.norm_le_norm_clm {j : κ₁ → κ} (hj : Function.Injective j) (y : κ₁ → V) : ‖y‖ ≤ ‖clm hj y‖ := by sorry

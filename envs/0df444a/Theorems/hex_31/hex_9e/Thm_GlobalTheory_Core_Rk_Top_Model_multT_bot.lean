-- Prove2me | Theorems.hex_31.hex_9e.Thm_GlobalTheory_Core_Rk_Top_Model_multT_bot
-- name    : GlobalTheory.Core.Rk.Top.Model.multT_bot
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:31:09.5062+00:00
-- url     : https://prove2.me/theorems/319e8d01-5137-5483-bd16-d43bfe7ff292
-- title:
--   Model: mult T bot
-- statement:
--   The Model construction uses the mult T bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L106-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L106-L121

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Forms
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top GlobalTheory.Core.Rk.Top.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}

theorem GlobalTheory.Core.Rk.Top.Model.multT_bot {V : HSp D} {S : D.what₂.Tau → SPar} (θ) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ)
    (hχ : ∀ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) → ∃ k ∈ U, k ∈ GfC V ∧ k ∈ J ∧ χ k ≠ 1) :
    MultT θ M J χ = ⊥ := by sorry

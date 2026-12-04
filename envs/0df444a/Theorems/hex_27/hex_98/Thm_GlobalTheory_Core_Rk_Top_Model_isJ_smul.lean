-- Prove2me | Theorems.hex_27.hex_98.Thm_GlobalTheory_Core_Rk_Top_Model_isJ_smul
-- name    : GlobalTheory.Core.Rk.Top.Model.isJ_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:20:50.280036+00:00
-- url     : https://prove2.me/theorems/2798500a-3861-517c-bcc5-7c48dd5ada3c
-- title:
--   Model: is J smul
-- statement:
--   The Model construction uses the is J smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L99-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/TopLevExists.lean#L99-L104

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

theorem GlobalTheory.Core.Rk.Top.Model.isJ_smul {S : D.what₂.Tau → SPar} {M : DSModel D.sp.X' S} {j : SmT M →ₗ[ℂ] (FrP D → ℂ)} (h : IsJ u M j) {a : ℂ} (ha : a ≠ 0) :
    IsJ u M (a • j) := by sorry

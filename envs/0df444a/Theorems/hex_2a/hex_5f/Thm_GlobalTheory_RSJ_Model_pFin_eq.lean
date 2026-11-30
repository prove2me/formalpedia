-- Prove2me | Theorems.hex_2a.hex_5f.Thm_GlobalTheory_RSJ_Model_pFin_eq
-- name    : GlobalTheory.RSJ.Model.pFin_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:23:50.675126+00:00
-- url     : https://prove2.me/theorems/2a5f46f0-0252-5165-8682-68ad830cd7ff
-- title:
--   Model: p Fin eq
-- statement:
--   The Model construction uses the p Fin eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L198-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/NegOneNotMemNatLat.lean#L198-L198

import Mathlib
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_50.hex_14.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NegOneNotMemNatLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.RSJ GlobalTheory.RSJ.Model
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.RSJ.Model.pFin_eq : GlobalTheory.RSJ.pFin E = GlobalTheory.CuspRep.pFin E := by sorry

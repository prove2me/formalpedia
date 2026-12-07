-- Prove2me | Theorems.hex_0b.hex_33.Thm_GlobalTheory_SqTop_Model_not_gBig_false
-- name    : GlobalTheory.SqTop.Model.not_gBig_false
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:22:39.033679+00:00
-- url     : https://prove2.me/theorems/0b338a4a-ee37-5900-99ef-97e75c4b50e5
-- title:
--   Model: not g Big false
-- statement:
--   The Model construction uses the not g Big false property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PlaceShiftStatements/AuxiliaryPrimeNeTypePrime.lean#L43-L50

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_df.hex_ea.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SetAtOfSizeAt
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_c8.hex_a1.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_AuxiliaryPrimeNeTypePrime
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.IndefR Formalism.IndefR.Links IsDedekindDomain NumberField
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum
open GlobalTheory GlobalTheory.SqTop GlobalTheory.SqTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SqTop.Model.not_gBig_false (ε : ℝ) (H : ∀ x₀ : ℝ, ∃ (D : D7) (large₂ : SizeData₂ D), large₂.sc.eps = ε ∧ x₀ ≤ large₂.sc.x ∧ Rec large₂ ∧
    Nonempty (Formalism.L2.Host.CharFrame D) ∧ D.host.pde % LevelStarExponents.condE D = 1 ∧ D.host.pde' % LevelStarExponents.condE D = 1) :
    ¬ GBig fun _ _ _ _ _ => False := by sorry

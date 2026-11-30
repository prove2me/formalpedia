-- Prove2me | Theorems.hex_15.hex_bd.Thm_GlobalTheory_HatNF_TaylorMinus_Dg_mul
-- name    : GlobalTheory.HatNF.TaylorMinus.Dg.mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T05:51:16.093468+00:00
-- url     : https://prove2.me/theorems/15bd96ad-c0b9-40ab-939f-e09ba45ef090
-- title:
--   Dg: mul
-- statement:
--   The Dg construction uses the mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsTaylorCoeffLeibnizRule.lean#L31-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MinusHatsTaylorCoeffLeibnizRule.lean#L31-L46

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_bd.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MinusHatsTaylorCoeffLeibnizRule
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TaylorMinus
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
variable {A : Type} [Ring A] [Algebra ℂ A] {r : ℕ}
variable {L : LevelData A r} {Y : ℂ}

theorem GlobalTheory.HatNF.TaylorMinus.Dg.mul {D E : ℕ} {Z W : ℂ → A} (h : Dg L Y D Z) (h' : Dg L Y E W) :
    Dg L Y (D + E) (fun y => Z y * W y) := by sorry

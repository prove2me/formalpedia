-- Prove2me | Theorems.hex_27.hex_63.Thm_GlobalTheory_HCF_absDetA_pos
-- name    : GlobalTheory.HCF.absDetA_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:15:06.195841+00:00
-- url     : https://prove2.me/theorems/27633770-d73b-5730-b97a-af24ee4592e6
-- title:
--   HCF: abs Det A pos
-- statement:
--   The HCF construction uses the abs Det A pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemBand.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneMemBand.lean#L16-L19

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_f7.hex_f1.Def_GroundTheory_AutomorphicForms_ReductionCore
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.HCF
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem GlobalTheory.HCF.absDetA_pos (g : GA E a) : 0 < absDetA g := by sorry

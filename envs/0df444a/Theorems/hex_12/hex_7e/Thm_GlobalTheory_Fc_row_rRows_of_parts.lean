-- Prove2me | Theorems.hex_12.hex_7e.Thm_GlobalTheory_Fc_row_rRows_of_parts
-- name    : GlobalTheory.Fc.row_rRows_of_parts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T03:25:07.753692+00:00
-- url     : https://prove2.me/theorems/127e0638-eb91-55bc-a763-54c3db96e6ef
-- title:
--   Fc: row r Rows of parts
-- statement:
--   The Fc construction uses the row r Rows of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionSelectionEvaluation.lean#L27-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartitionSelectionEvaluation.lean#L27-L69

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_ff.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapBaseTiedSel
import Definitions.hex_c8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingClassesFrozen
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartitionSelectionEvaluation
import Theorems.hex_42.hex_a9.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_zs
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_a7.hex_7a.Thm_Formalism_FourierDecayAlt_P_LEx1_L3
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_2b.hex_f5.Thm_Formalism_FourierDecayAlt_P_LEx2_L3
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc
open RowsParts

theorem GlobalTheory.Fc.row_rRows_of_parts : ∀ (DR : R1.DefT) (Q : V4.Slot) (Lk : LkT Bundle), Row Q Lk (fun 𝒜 σ => ∃ τ : TieSel σ, Ind.EvWC (fun _ => True) Ind.Small 𝒜 (partSel σ τ) ∧ Ind.EvWC (fun _ => True) Ind.L3 𝒜 (partSel σ τ) ∧ Ind.EvWC (fun Fm => DIVinN Fm) Ind.ON 𝒜 (partSel σ τ) ∧ Ind.EvWC (fun _ => True) Ind.L6 𝒜 (partSel σ τ) ∧ Ind.EvWC (fun Fm => DIVinN Fm) Ind.FUN 𝒜 (partSel σ τ)) → Row Q Lk (Ind.EvW (Bd := Bundle) fun _ _ _ b => (b.B.Q.Rl.toCx3 b.B.Q.F).MIstar2 (b.B.Q.F.eV (b.B.Q.Rl.toCx3 b.B.Q.F).zs) b.B.Q.sEE) → Row Q Lk (Ind.EvW (Bd := Bundle) fun _ _ _ b => Formalism.L2.Rows.RowsHoldKap3 b.P) → Row Q Lk (Ind.EvWC (Bd := Bundle) (fun _ => True) fun C CH D O c b => DR D O c b C CH) → R1.RestRowsConditionAtBundlePoints DR Q Lk := by sorry

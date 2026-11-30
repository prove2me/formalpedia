-- Prove2me | Theorems.hex_44.hex_a7.Thm_P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79
-- name    : P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:31.433291+00:00
-- url     : https://prove2.me/theorems/44a7b049-f41e-5fd6-a295-6e1b54fcbf82
-- title:
--   P2 M Global Theory Wedge Den alternating Map sum smul eq det smul  82313561ff79: P2 M Global Theory Wedge Den alternating Map sum smul eq det smul  82313561ff79
-- statement:
--   The P2 M Global Theory Wedge Den alternating Map sum smul eq det smul  82313561ff79 construction uses the P2 M Global Theory Wedge Den alternating Map sum smul eq det smul  82313561ff79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpan.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExteriorWedgeEqOfLocalizedSpan.lean#L8-L18

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_ff.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingMapLinearCombination
import Definitions.hex_cc.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExteriorWedgeEqOfLocalizedSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.WedgeDen

theorem P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79 {L M N : Type} [Field L] [AddCommGroup M] [Module L M]
    [AddCommGroup N] [Module L N] {n : ℕ} (f : M [⋀^Fin n]→ₗ[L] N) (g : Fin n → M)
    (a : Fin n → Fin n → L) :
    f (fun i => ∑ l, a i l • g l) = (Matrix.of a).det • f g := by sorry

alias «GlobalTheory».«WedgeDen».«alternatingMap_sum_smul_eq_det_smul'» := P2M_GlobalTheory_WedgeDen_alternatingMap_sum_smul_eq_det_smul__82313561ff79

-- Prove2me | Theorems.hex_05.hex_9d.Thm_P2M_GlobalTheory_MeanTop_Wts_abs_u__le_fde83b4a2094
-- name    : P2M_GlobalTheory_MeanTop_Wts_abs_u__le_fde83b4a2094
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:13:23.770868+00:00
-- url     : https://prove2.me/theorems/059d8c4d-a1d8-54d8-8453-8340c0ef4f12
-- title:
--   P2 M Global Theory Mean Top Wts abs u  le fde83b4a2094: P2 M Global Theory Mean Top Wts abs u  le fde83b4a2094
-- statement:
--   The P2 M Global Theory Mean Top Wts abs u  le fde83b4a2094 construction uses the P2 M Global Theory Mean Top Wts abs u  le fde83b4a2094 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightDivisionL1Bound.lean#L36-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightDivisionL1Bound.lean#L36-L48

import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_b2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightEntriesSignsSizesStatement
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedWeightGapsBlockAndBarStatement
import Definitions.hex_4a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightDivisionL1Bound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField GlobalTheory.MeanTop
open GlobalTheory GlobalTheory.MeanTop

theorem P2M_GlobalTheory_MeanTop_Wts_abs_u__le_fde83b4a2094 {ι : Type} [Fintype ι] {N : ℕ} (W : Wts ι N) (hH : W.Hyp) (hD : W.IsDiv) (τ : ι) (i : Fin N) :
    |W.u' τ i| ≤ |W.u1 τ i| := by sorry

alias «GlobalTheory».«MeanTop».«Wts».«abs_u'_le» := P2M_GlobalTheory_MeanTop_Wts_abs_u__le_fde83b4a2094

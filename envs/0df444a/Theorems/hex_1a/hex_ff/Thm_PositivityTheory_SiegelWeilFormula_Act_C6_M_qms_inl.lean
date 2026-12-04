-- Prove2me | Theorems.hex_1a.hex_ff.Thm_PositivityTheory_SiegelWeilFormula_Act_C6_M_qms_inl
-- name    : PositivityTheory.SiegelWeilFormula.Act.C6.M.qms_inl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T10:04:52.774726+00:00
-- url     : https://prove2.me/theorems/1aff48cb-0374-59be-b65c-01174555cce1
-- title:
--   M: qms inl
-- statement:
--   The M construction uses the qms inl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/ShiftCoordinatesColumn.lean#L16-L18

import Definitions.hex_11.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ParabolicBlockForms_UpperBlockRankOneUpdate
import Definitions.hex_b9.hex_4f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_IncMTranspose
import Definitions.hex_8a.hex_6a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_ShiftCoordinatesColumn
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix PositivityTheory.SiegelWeilFormula.Act.C4.Bq
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.C6 PositivityTheory.SiegelWeilFormula.Act.C6.M
variable {R : Type} [CommRing R] (s : R →+* R) (e : R) {n : ℕ} (i₀ : Fin n)
variable {s e i₀}

theorem PositivityTheory.SiegelWeilFormula.Act.C6.M.qms_inl (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R) (a : Fin n) (d : Fin n ⊕ Fin n) :
    (kunf.jw n e * M.map s) (Sum.inl a) d = s (M (Sum.inr a) d) := by sorry

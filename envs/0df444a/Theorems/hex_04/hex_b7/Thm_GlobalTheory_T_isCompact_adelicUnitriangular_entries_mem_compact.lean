-- Prove2me | Theorems.hex_04.hex_b7.Thm_GlobalTheory_T_isCompact_adelicUnitriangular_entries_mem_compact
-- name    : GlobalTheory.T.isCompact_adelicUnitriangular_entries_mem_compact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:11:00.538342+00:00
-- url     : https://prove2.me/theorems/04b7574d-af7a-4b73-aa12-386bcd3c460b
-- title:
--   T: is Compact adelic Unitriangular entries mem compact
-- statement:
--   The T construction uses the is Compact adelic Unitriangular entries mem compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactAdelicUnitriangularEntriesMemCompactStatement.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsCompactAdelicUnitriangularEntriesMemCompactStatement.lean#L10-L12

import Mathlib
import Definitions.hex_ed.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactAdelicUnitriangularEntriesMemCompact
import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_81.hex_78.Def_GroundTheory_GlobalFields_TateThesis_AdeleMeasure
import Definitions.hex_8e.hex_4d.Def_GroundTheory_GlobalFields_Adele_Discrete
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_f6.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCompactAdelicUnitriangularEntriesMemCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isCompact_adelicUnitriangular_entries_mem_compact : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (C : Set (Ad E)), IsCompact C →
    IsCompact {g : GA E n | g ∈ GlobalTheory.CellDec.NA E n ∧ ∀ i j : Fin n, i < j → (g : Matrix (Fin n) (Fin n) (Ad E)) i j ∈ C} := by sorry

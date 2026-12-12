-- Prove2me | Theorems.hex_28.hex_ea.Thm_Airr_9SJV2G_CliffordOddLocaliser_pauli_localiser_traces
-- name    : Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_traces
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:34:31.917915+00:00
-- url     : https://prove2.me/theorems/28ea0ea6-01f2-5039-9573-75fbaff48e78
-- title:
--   Pauli localiser traces (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_traces` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L113-L117

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.pauli_localiser_traces :
    mat4Tr pauliL0 = GInt.zero ∧
    mat4Tr (mat4Mul pauliL0 pauliL0) = ⟨12, 0⟩ ∧
    mat4Tr (mat4Mul (mat4Mul pauliL0 pauliL0) pauliL0) = ⟨-24, 0⟩ := by sorry

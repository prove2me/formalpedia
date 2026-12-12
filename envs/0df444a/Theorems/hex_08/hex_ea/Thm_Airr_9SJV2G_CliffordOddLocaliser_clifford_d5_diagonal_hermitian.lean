-- Prove2me | Theorems.hex_08.hex_ea.Thm_Airr_9SJV2G_CliffordOddLocaliser_clifford_d5_diagonal_hermitian
-- name    : Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_hermitian
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T09:35:57.231523+00:00
-- url     : https://prove2.me/theorems/08ead374-774a-5fa0-a883-b851041726b7
-- title:
--   Clifford d5 diagonal hermitian (ARR-2026-0T8VR98ND49SJV2G)
-- statement:
--   Formalized theorem `Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_hermitian` from **Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers** (`ARR-2026-0T8VR98ND49SJV2G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CliffordOddLocaliser.lean` (`ARR-2026-0T8VR98ND49SJV2G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Topological Capacity, Unitarity Deficits, and Sharp Commutator-Gap Uncertainty Laws for Clifford and Odd Spectral Localisers", AIRR.SCIENCE record ARR-2026-0T8VR98ND49SJV2G, https://airr.science/papers/ARR-2026-0T8VR98ND49SJV2G/ — src/lean/CliffordOddLocaliser.lean#L422-L426

import Definitions.hex_08.hex_39.Def_CliffordOddLocaliser_9SJV2G

open Airr_9SJV2G.CliffordOddLocaliser Airr_9SJV2G.CliffordOddLocaliser.GInt Airr_9SJV2G CliffordOddLocaliser GInt

theorem Airr_9SJV2G.CliffordOddLocaliser.clifford_d5_diagonal_hermitian :
    (∀ r c : Fin 16, cliffordD5L0 r c = ⟨d5L0Int r c, 0⟩) ∧
    (∀ r c : Fin 16, cliffordD5Gd r c = ⟨d5GdInt r c, 0⟩) ∧
    (∀ r c : Fin 16, d5L0Int c r = d5L0Int r c) := by sorry

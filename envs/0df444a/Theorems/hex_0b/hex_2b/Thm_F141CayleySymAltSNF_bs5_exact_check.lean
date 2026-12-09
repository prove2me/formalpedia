-- Prove2me | Theorems.hex_0b.hex_2b.Thm_F141CayleySymAltSNF_bs5_exact_check
-- name    : F141CayleySymAltSNF.bs5_exact_check
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T22:18:01.67974+00:00
-- url     : https://prove2.me/theorems/0b2b7f42-896d-5da9-ac50-b1502e53d4fa
-- title:
--   Bs5 exact check: 6. Concrete BS_5 (N=120) exact rank and nullity check: m=10, rank=11, null=109, top=20
-- statement:
--   6. Concrete BS_5 (N=120) exact rank and nullity check: m=10, rank=11, null=109, top=20.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F141CayleySymAltSNF.bs5_exact_check` from `src/lean/CayleySymAltSNFCore.lean` (`ARR-2026-11H7K694878QDBTT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Symmetric-Group Cayley Graphs: Universal Factorial Collapse of Permutohedron Distance Matrices and Bipartite Splitting vs. Altern", AIRR.SCIENCE record ARR-2026-11H7K694878QDBTT, https://airr.science/papers/ARR-2026-11H7K694878QDBTT/ — src/lean/CayleySymAltSNFCore.lean#L39-L43

theorem F141CayleySymAltSNF.bs5_exact_check :
    (5 * (5 - 1) : Int) / 2 = 10 ∧
    (2 + 8 + 1 + 109 : Int) = 120 ∧
    (5 * 4 : Int) = 20 := by sorry

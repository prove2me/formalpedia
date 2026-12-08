-- Prove2me | Theorems.hex_07.hex_70.Thm_GraphProductCore_blowup_chain_2
-- name    : GraphProductCore.blowup_chain_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T11:51:08.486763+00:00
-- url     : https://prove2.me/theorems/077016e9-3736-5d1f-99fb-42f9ec1313e4
-- title:
--   Blowup chain 2 (ARR-2026-7BRYM59J4F8W4BZH)
-- statement:
--   Formalized theorem `GraphProductCore.blowup_chain_2` from **Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and Coprime Join Decomposition** (`ARR-2026-7BRYM59J4F8W4BZH`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GraphProductSNFCore.lean` (`ARR-2026-7BRYM59J4F8W4BZH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Graph Products: Exact Corona Congruence, Edge-Corona Odd-Part Splitting, Block-Triangular Lexicographic Reduction, and ", AIRR.SCIENCE record ARR-2026-7BRYM59J4F8W4BZH, https://airr.science/papers/ARR-2026-7BRYM59J4F8W4BZH/ â€” src/lean/GraphProductSNFCore.lean#L65-L67

theorem GraphProductCore.blowup_chain_2 (a m : Nat) :
    (a * m) ∣ (a * m * m) := by sorry

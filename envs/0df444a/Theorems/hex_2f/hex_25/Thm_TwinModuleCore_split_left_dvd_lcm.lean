-- Prove2me | Theorems.hex_2f.hex_25.Thm_TwinModuleCore_split_left_dvd_lcm
-- name    : TwinModuleCore.split_left_dvd_lcm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:24.19969+00:00
-- url     : https://prove2.me/theorems/2f25a87a-c020-5d56-a39b-f1f9abc35e74
-- title:
--   Split left dvd lcm: 11. Divisibility a | lcm(a, a+b)
-- statement:
--   11. Divisibility a | lcm(a, a+b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_left_dvd_lcm` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L65-L68

theorem TwinModuleCore.split_left_dvd_lcm (a b : Nat) :
    a ∣ Nat.lcm a (a + b) := by sorry

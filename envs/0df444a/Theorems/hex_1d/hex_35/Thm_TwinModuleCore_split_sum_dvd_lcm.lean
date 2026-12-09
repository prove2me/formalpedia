-- Prove2me | Theorems.hex_1d.hex_35.Thm_TwinModuleCore_split_sum_dvd_lcm
-- name    : TwinModuleCore.split_sum_dvd_lcm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T05:16:30.35563+00:00
-- url     : https://prove2.me/theorems/1d35012a-689f-5c9e-9b13-120ba172dece
-- title:
--   Split sum dvd lcm: 12. Divisibility (a+b) | lcm(a, a+b)
-- statement:
--   12. Divisibility (a+b) | lcm(a, a+b).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwinModuleCore.split_sum_dvd_lcm` from `src/lean/TwinModuleSNFCore.lean` (`ARR-2026-3W4QWH1Q2R8QKV62`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms under Twin-Module Contraction: Exact GL_N(Z) Similarity Compression, Tree-Quotient Blow-Up Laws, and Closed-Form Split and", AIRR.SCIENCE record ARR-2026-3W4QWH1Q2R8QKV62, https://airr.science/papers/ARR-2026-3W4QWH1Q2R8QKV62/ â€” src/lean/TwinModuleSNFCore.lean#L70-L73

theorem TwinModuleCore.split_sum_dvd_lcm (a b : Nat) :
    (a + b) ∣ Nat.lcm a (a + b) := by sorry

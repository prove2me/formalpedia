-- Prove2me | Theorems.hex_32.hex_51.Thm_SeidelTwoGraphSNFCore_multipartite_m_coprime_2m1
-- name    : SeidelTwoGraphSNFCore.multipartite_m_coprime_2m1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:51:16.543883+00:00
-- url     : https://prove2.me/theorems/325159cc-34d9-5717-96a2-554489c8d659
-- title:
--   Multipartite m coprime 2m1: 8. Theorem 4.1: Exact Bezout coprimality gcd(m, 2*m - 1) = 1 for all m >= 1
-- statement:
--   8. Theorem 4.1: Exact Bezout coprimality gcd(m, 2*m - 1) = 1 for all m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SeidelTwoGraphSNFCore.multipartite_m_coprime_2m1` from `src/lean/SeidelTwoGraphSNFCore.lean` (`ARR-2026-0SPKZHRP9H917BHH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Seidel Matrices and Two-Graphs: Modulo-4 2-Adic Trichotomy, Unconditional Twin Compression, Complete Multipartite Laws,", AIRR.SCIENCE record ARR-2026-0SPKZHRP9H917BHH, https://airr.science/papers/ARR-2026-0SPKZHRP9H917BHH/ â€” src/lean/SeidelTwoGraphSNFCore.lean#L63-L73

theorem SeidelTwoGraphSNFCore.multipartite_m_coprime_2m1 (m : Nat) (hm : m ≥ 1) :
    Nat.gcd m (2 * m - 1) = 1 := by sorry

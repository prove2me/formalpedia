-- Prove2me | Theorems.hex_45.hex_47.Thm_IOM_table_1_right
-- name    : IOM.table_1_right
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T13:02:28.404368+00:00
-- url     : https://prove2.me/theorems/4547f445-fda9-575d-ae4c-d3ed6133e1c3
-- title:
--   Table 1 (right) — β(r_max) for each range of r_max
-- statement:
--   Let $\beta(r_{\max}) = \max\{\alpha_r \mid 0 \le r \le r_{\max}\}$, where $\alpha_r$ is the number of distinct strings $\mathsf{str}_{32}(\mathsf{int}(Y) + r \bmod 2^{32}) \oplus Y$ with $Y \in \{0,1\}^{32}$. For each of the eighteen rows of Table 1 (right), every $r_{\max}$ in the row's range satisfies $\beta(r_{\max}) \le 2^k$, with $k$ the row's exponent:
--
--   | Range of $r_{\max}$ | bound |
--   |---|---|
--   | `0x00000001`–`0x00000002` | $2^5$ |
--   | `0x00000003`–`0x00000004` | $2^6$ |
--   | `0x00000005`–`0x0000000a` | $2^7$ |
--   | `0x0000000b`–`0x00000024` | $2^8$ |
--   | `0x00000025`–`0x00000054` | $2^9$ |
--   | `0x00000055`–`0x0000012a` | $2^{10}$ |
--   | `0x0000012b`–`0x00000454` | $2^{11}$ |
--   | `0x00000455`–`0x00000954` | $2^{12}$ |
--   | `0x00000955`–`0x000024aa` | $2^{13}$ |
--   | `0x000024ab`–`0x00005554` | $2^{14}$ |
--   | `0x00005555`–`0x00012aaa` | $2^{15}$ |
--   | `0x00012aab`–`0x00049554` | $2^{16}$ |
--   | `0x00049555`–`0x000aaaaa` | $2^{17}$ |
--   | `0x000aaaab`–`0x00255554` | $2^{18}$ |
--   | `0x00255555`–`0x00955554` | $2^{19}$ |
--   | `0x00955555`–`0x02555554` | $2^{20}$ |
--   | `0x02555555`–`0x0a555554` | $2^{21}$ |
--   | `0x0a555555`–`0xffffffff` | $2^{22}$ |
--
--   **Formalization note.** The table's column $\beta(r_{\max})$ lists the power of two that bounds $\alpha_r$ on the range, not the maximum itself (p. 10: "$\beta(r_{\max})$ is the upper bound of $\alpha_r$"); the definitions bundle takes $\beta(r_{\max})$ to be the maximum, so each row is stated as an inequality. The row ranges are transcribed from the page image.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 10, Table 1 (right)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem table_1_right :
    ∀ row ∈ ([(0x00000001, 0x00000002, 5), (0x00000003, 0x00000004, 6), (0x00000005, 0x0000000a, 7),
        (0x0000000b, 0x00000024, 8), (0x00000025, 0x00000054, 9), (0x00000055, 0x0000012a, 10),
        (0x0000012b, 0x00000454, 11), (0x00000455, 0x00000954, 12), (0x00000955, 0x000024aa, 13),
        (0x000024ab, 0x00005554, 14), (0x00005555, 0x00012aaa, 15), (0x00012aab, 0x00049554, 16),
        (0x00049555, 0x000aaaaa, 17), (0x000aaaab, 0x00255554, 18), (0x00255555, 0x00955554, 19),
        (0x00955555, 0x02555554, 20), (0x02555555, 0x0a555554, 21), (0x0a555555, 0xffffffff, 22)] :
        List (ℕ × ℕ × ℕ)),
      ∀ rmax, row.1 ≤ rmax → rmax ≤ row.2.1 → beta rmax ≤ 2 ^ row.2.2 := by sorry

end IOM

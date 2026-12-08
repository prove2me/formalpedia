-- Prove2me | Theorems.hex_2b.hex_f2.Thm_SuperaddPerm_sec44_numerical_values
-- name    : SuperaddPerm.sec44_numerical_values
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:06.920633+00:00
-- url     : https://prove2.me/theorems/2bf20cfb-0e29-5671-a94b-a51bc4bdc7e3
-- title:
--   Section 4.4 — $E_{195,5/39}(T_{\rm NA})=4.788343820071748458\ldots$, $H_{\rm Bell}=9.576687612235380095\ldots$, margin $2.7908116821\ldots\times10^{-8}$
-- statement:
--   $E_{195,5/39}(T_{\rm NA})=4.788343820071748458\ldots$, $H_{\rm Bell}=9.576687612235380095\ldots$, and hence the numerical margin $2E_{195,5/39}(T_{\rm NA})-H_{\rm Bell}=2.7908116821\ldots\times10^{-8}$; in particular $H_{\rm Bell}<2E_{195,5/39}(T_{\rm NA})$. Each printed decimal is correct to half a unit in its last printed digit, i.e. within $5\cdot10^{-19}$.
--
--   Differences from the source:
--   - reading: printed decimals ending in '…' → each value within 5·10⁻¹⁹ (half a unit of the last printed digit) of the printed decimal, plus the consequence H_Bell < 2E; reason: H_Bell = 9.57668761223538009472…, printed …095: the decimals are correctly rounded, not truncated (a truncation reading would make the H_Bell clause false); the intermediate z of (191) is not part of the claim
--   - encoding: log (natural, Section 4.4 numerics) → Real.log / Real.negMulLog; reason: the paper's numerics (H_Bell = 9.5767, 8(1 + log s) < 151) are in nats; same values
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 4.4, numerical values of E_{195,5/39}(T_NA) and H_Bell, p. 28

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

namespace SuperaddPerm

/-- Section 4.4, numerical values of `E_{195,5/39}(T_NA)` and `H_Bell`, arXiv:2608.25961v2, p. 28.
`E_{195,5/39}(T_NA) = 4.788343820071748458…`, `H_Bell = 9.576687612235380095…`, and the margin
`2E_{195,5/39}(T_NA) − H_Bell = 2.7908116821… × 10⁻⁸`; each printed decimal is read as correct to
half a unit in its last printed digit (`5 · 10⁻¹⁹`). In particular `H_Bell < 2E_{195,5/39}(T_NA)`. -/
theorem sec44_numerical_values :
    |EkT 195 (5 / 39) TNA - 4.788343820071748458| ≤ 5 / 10 ^ 19 ∧
    |HBell - 9.576687612235380095| ≤ 5 / 10 ^ 19 ∧
    |(2 * EkT 195 (5 / 39) TNA - HBell) - 2.7908116821 / 10 ^ 8| ≤ 5 / 10 ^ 19 ∧
    HBell < 2 * EkT 195 (5 / 39) TNA := by sorry

end SuperaddPerm

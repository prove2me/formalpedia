-- Prove2me | Theorems.hex_43.hex_e0.Thm_IOM_eq_8_printed
-- name    : IOM.eq_8_printed
-- status  : Disproved
-- author  : @dbenbenn
-- created : 2026-11-27T15:01:32.742505+00:00
-- url     : https://prove2.me/theorems/43e0bd68-d87a-5a8f-9839-bc5441da58aa
-- title:
--   IOM §5.3, eq. (8) as printed — the attack's advantage is at least 94/2^128 (false)
-- statement:
--   Let $64 \le \tau \le 128$, and let $\mathcal{A}$ be the adversary of Iwata–Ohashi–Minematsu's §5.3 (the bundle's `IOM.attackAdv`): it queries $(N_1, \varepsilon, 0^{5 \cdot 128})$ and $(N_2, \varepsilon, 0^{128})$, with $N_1 = 0^{68} \,\|\, 0010$ and $N_2 = 0^{68} \,\|\, 0110$, receives $(C_1, T_1)$ and $(C_2, T_2)$, splits $C_1$ into blocks $C_1[1], \ldots, C_1[5]$, and outputs 1 if $C_1[1] = C_2$ or $C_1[2] = C_2$ or $C_1[3] = C_2$ or $C_1[5] = C_2$. Then its privacy advantage against GCM with a uniformly random function $F : \{0,1\}^{128} \to \{0,1\}^{128}$ in place of the blockcipher is at least $94/2^{128}$:
--   $$\Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_F} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] \ge \frac{94}{2^{128}}.$$
--
--   This is eq. (8) of the paper as printed (p. 7, with $n = 128$): “Therefore, we have $\mathbf{Adv}^{\mathrm{priv}}_{\mathrm{GCM}[\mathrm{Rand}(n),\tau]}(\mathcal{A}) = \Pr[\mathcal{A}^{\mathrm{GCM}\text{-}\mathcal{E}_F} \Rightarrow 1] - \Pr[\mathcal{A}^{\text{\textdollar}} \Rightarrow 1] \geq \frac{94}{2^n}$. (8)” It is not a claim of the mission: the mission's milestone `IOM.eq_8` (https://prove2.me/theorems/97e930b4-5358-5247-bb36-3006ca82be1e) states the exact value $94(1 - 2^{-128})^4/2^{128}$, which is smaller than $94/2^{128}$, so this printed inequality is false. It is published so that its disproof backs the Correction note on that milestone.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 7, §5.3, eq. (8) as printed, false: the exact value is the milestone IOM.eq_8

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_8_printed (τ : ℕ) (hτ : 64 ≤ τ ∧ τ ≤ 128) :
    (94 : ℝ) / 2 ^ 128 ≤ advPriv τ randFunc attackAdv := by sorry

end IOM

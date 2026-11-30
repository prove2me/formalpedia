-- Prove2me | Theorems.hex_13.hex_0e.Thm_IOM_eq_3
-- name    : IOM.eq_3
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:31:22.83768+00:00
-- url     : https://prove2.me/theorems/130e0472-7138-4666-910f-aeee25a95d4d
-- title:
--   §5.2, eq. (3) — 32 solutions, so McGrew–Viega's Lemma 3 fails
-- statement:
--   Let $N_1 = 0^{68} \,\|\, 0010$ and $N_2 = 0^{68} \,\|\, 0110$, two 72-bit nonces, and let $U_1 = 0^{68} \,\|\, 0010 \,\|\, 0^{56}$, $U_2 = 0^{68} \,\|\, 0110 \,\|\, 0^{56}$ and $V = 0^{120} \,\|\, 01001000$ (the hexadecimal blocks $(\mathtt{0x0})^{17} \,\|\, \mathtt{0x2} \,\|\, (\mathtt{0x0})^{14}$, $(\mathtt{0x0})^{17} \,\|\, \mathtt{0x6} \,\|\, (\mathtt{0x0})^{14}$ and $(\mathtt{0x0})^{30} \,\|\, \mathtt{0x48}$). Then:
--   1. for every 128-bit block $L$, $\mathsf{Coll}_L(1, N_1, N_2)$ holds if and only if $\mathsf{inc}^1(U_1 \cdot L^2 \oplus V \cdot L) \oplus (U_2 \cdot L^2 \oplus V \cdot L) = 0^{128}$ (eq. (3));
--   2. exactly 32 blocks $L$ satisfy eq. (3), and they are the 32 blocks of Table 2 (Appendix A, p. 15), written in hexadecimal with the leftmost bit most significant;
--   3. $\Pr_L[\mathsf{Coll}_L(1, N_1, N_2)] > 2/2^{128}$.
--
--   Here $\mathsf{Coll}_L(r, N_1, N_2)$ is the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^{128}$, and $\Pr_L$ is over $L$ uniform on 128-bit blocks.
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), pp. 6–7, §5.2, eq. (3) and its 32 solutions

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_3 :
    (∀ L : Block, Coll L 1 exN₁ exN₂ ↔
      inc (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    {L : Block | inc (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0}.ncard = 32 ∧
    {L : Block | inc (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0x7f6db6d2db6db6db6db6db6492492492#128, 0x7f6db6dadb6db6db6db6db6492492492#128,
      0x81b6db776db6db6db6db6dadb6db6db6#128, 0x81b6db676db6db6db6db6dadb6db6db6#128,
      0xbe00003c000000000000003fffffffff#128, 0xbe00001c000000000000003fffffffff#128,
      0xc16db6aadb6db6db6db6db1b6db6db6d#128, 0xc16db6eadb6db6db6db6db1b6db6db6d#128,
      0x3fb6db876db6db6db6db6d5249249249#128, 0x3fb6db076db6db6db6db6d5249249249#128,
      0x000001dc00000000000001c000000000#128, 0x000000dc00000000000001c000000000#128,
      0x7f6db56adb6db6db6db6d8e492492492#128, 0x7f6db76adb6db6db6db6d8e492492492#128,
      0x81b6dc076db6db6db6db6aadb6db6db6#128, 0x81b6d8076db6db6db6db6aadb6db6db6#128,
      0xbe000edc0000000000000e3fffffffff#128, 0xbe0006dc0000000000000e3fffffffff#128,
      0xc16dab6adb6db6db6db6c71b6db6db6d#128, 0xc16dbb6adb6db6db6db6c71b6db6db6d#128,
      0x3fb6e0076db6db6db6db555249249249#128, 0x3fb6c0076db6db6db6db555249249249#128,
      0x000076dc00000000000071c000000000#128, 0x000036dc00000000000071c000000000#128,
      0x7f6d5b6adb6db6db6db638e492492492#128, 0x7f6ddb6adb6db6db6db638e492492492#128,
      0x81b700076db6db6db6daaaadb6db6db6#128, 0x81b600076db6db6db6daaaadb6db6db6#128,
      0xbe03b6dc0000000000038e3fffffffff#128, 0xbe01b6dc0000000000038e3fffffffff#128,
      0xc16adb6adb6db6db6db1c71b6db6db6d#128, 0x00000004000000000000000000000000#128} : Set Block) ∧
    2 / 2 ^ 128 < probL fun L => Coll L 1 exN₁ exN₂ := by sorry

end IOM

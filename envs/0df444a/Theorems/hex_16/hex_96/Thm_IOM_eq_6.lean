-- Prove2me | Theorems.hex_16.hex_96.Thm_IOM_eq_6
-- name    : IOM.eq_6
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-27T11:36:49.746689+00:00
-- url     : https://prove2.me/theorems/16962679-924a-4974-a18d-6970180b73b7
-- title:
--   §5.2, eqs. (4)–(6) — 94 keys give a counter collision
-- statement:
--   For the nonces $N_1 = 0^{68} \,\|\, 0010$ and $N_2 = 0^{68} \,\|\, 0110$ of §5.2:
--   1. for every block $L$, $\mathsf{Coll}_L(2, N_1, N_2)$ holds iff $\mathsf{inc}^2(U_1 \cdot L^2 \oplus V \cdot L) \oplus (U_2 \cdot L^2 \oplus V \cdot L) = 0^{128}$ (eq. (4)), and $\mathsf{Coll}_L(4, N_1, N_2)$ iff the same with $\mathsf{inc}^4$ (eq. (5)), with $U_1$, $U_2$, $V$ as in eq. (3); the solutions of (4) are exactly the 31 blocks of Table 3 and those of (5) exactly the 30 blocks of Table 4 (Appendix A, p. 16); so exactly 31 blocks satisfy $\mathsf{Coll}_L(2, N_1, N_2)$ and exactly 30 satisfy $\mathsf{Coll}_L(4, N_1, N_2)$;
--   2. the solution sets of $\mathsf{Coll}_L(1, \cdot)$, $\mathsf{Coll}_L(2, \cdot)$ and $\mathsf{Coll}_L(4, \cdot)$ are pairwise disjoint, and none contains $0^{128}$;
--   3. $L = 0^{128}$ satisfies $\mathsf{Coll}_L(0, N_1, N_2)$;
--   4. $\Pr_L\big[\bigvee_{r = 0, 1, 2, 4} \mathsf{Coll}_L(r, N_1, N_2)\big] \ge 94/2^{128}$ (eq. (6));
--   5. no block $L$ satisfies $\mathsf{Coll}_L(3, N_1, N_2)$.
--
--   Here $\mathsf{Coll}_L(r, N_1, N_2)$ is the event $\mathsf{inc}^r(\mathsf{GHASH}_L(\varepsilon, N_1)) \oplus \mathsf{GHASH}_L(\varepsilon, N_2) = 0^{128}$; eqs. (4) and (5) are this event for $r = 2, 4$, written out as in eq. (3).
-- source:
--   Iwata, T., Ohashi, K., Minematsu, K., Breaking and Repairing GCM Security Proofs, in: Advances in Cryptology – CRYPTO 2012, Lecture Notes in Computer Science 7417, Springer, 2012, 31–49, https://doi.org/10.1007/978-3-642-32009-5_3 (full version: IACR ePrint 2012/438, https://eprint.iacr.org/2012/438, whose page numbers are cited), p. 7, §5.2, eqs. (4)–(6)

import Definitions.hex_98.hex_24.Def_IOM_GCM

namespace IOM

theorem eq_6 :
    (∀ L : Block, Coll L 2 exN₁ exN₂ ↔
      inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    (∀ L : Block, Coll L 4 exN₁ exN₂ ↔
      inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0) ∧
    {L : Block | inc^[2] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0x7f6db6d6db6db6db6db6db6492492492#128, 0x7f6db6dedb6db6db6db6db6492492492#128,
      0x81b6db736db6db6db6db6dadb6db6db6#128, 0x81b6db636db6db6db6db6dadb6db6db6#128,
      0xbe000038000000000000003fffffffff#128, 0xbe000018000000000000003fffffffff#128,
      0xc16db6aedb6db6db6db6db1b6db6db6d#128, 0xc16db6eedb6db6db6db6db1b6db6db6d#128,
      0x3fb6db836db6db6db6db6d5249249249#128, 0x3fb6db036db6db6db6db6d5249249249#128,
      0x000001d800000000000001c000000000#128, 0x000000d800000000000001c000000000#128,
      0x7f6db56edb6db6db6db6d8e492492492#128, 0x7f6db76edb6db6db6db6d8e492492492#128,
      0x81b6dc036db6db6db6db6aadb6db6db6#128, 0x81b6d8036db6db6db6db6aadb6db6db6#128,
      0xbe000ed80000000000000e3fffffffff#128, 0xbe0006d80000000000000e3fffffffff#128,
      0xc16dab6edb6db6db6db6c71b6db6db6d#128, 0xc16dbb6edb6db6db6db6c71b6db6db6d#128,
      0x3fb6e0036db6db6db6db555249249249#128, 0x3fb6c0036db6db6db6db555249249249#128,
      0x000076d800000000000071c000000000#128, 0x000036d800000000000071c000000000#128,
      0x7f6d5b6edb6db6db6db638e492492492#128, 0x7f6ddb6edb6db6db6db638e492492492#128,
      0x81b700036db6db6db6daaaadb6db6db6#128, 0x81b600036db6db6db6daaaadb6db6db6#128,
      0xbe03b6d80000000000038e3fffffffff#128, 0xbe01b6d80000000000038e3fffffffff#128,
      0xc16adb6edb6db6db6db1c71b6db6db6d#128} : Set Block) ∧
    {L : Block | inc^[4] (gmul 0x00000000000000000200000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) ^^^
        (gmul 0x00000000000000000600000000000000#128 (gpow L 2) ^^^ gmul 0x48#128 L) = 0} =
      ({0xbe076db80000000000071c7fffffffff#128, 0xc16c000edb6db6db6db5555b6db6db6d#128,
      0xc16e000edb6db6db6db5555b6db6db6d#128, 0xfedbb6d5b6db6db6db6c71c924924924#128,
      0xfedab6d5b6db6db6db6c71c924924924#128, 0x00006db8000000000000e38000000000#128,
      0x0000edb8000000000000e38000000000#128, 0x7f6d800edb6db6db6db6aaa492492492#128,
      0x7f6dc00edb6db6db6db6aaa492492492#128, 0x40db76d5b6db6db6db6d8e36db6db6db#128,
      0x40db56d5b6db6db6db6d8e36db6db6db#128, 0xbe000db80000000000001c7fffffffff#128,
      0xbe001db80000000000001c7fffffffff#128, 0xc16db00edb6db6db6db6d55b6db6db6d#128,
      0xc16db80edb6db6db6db6d55b6db6db6d#128, 0xfedb6ed5b6db6db6db6db1c924924924#128,
      0xfedb6ad5b6db6db6db6db1c924924924#128, 0x000001b8000000000000038000000000#128,
      0x000003b8000000000000038000000000#128, 0x7f6db60edb6db6db6db6daa492492492#128,
      0x7f6db70edb6db6db6db6daa492492492#128, 0x40db6dd5b6db6db6db6db636db6db6db#128,
      0x40db6d55b6db6db6db6db636db6db6db#128, 0xbe000038000000000000007fffffffff#128,
      0xbe000078000000000000007fffffffff#128, 0xc16db6cedb6db6db6db6db5b6db6db6d#128,
      0xc16db6eedb6db6db6db6db5b6db6db6d#128, 0xfedb6db5b6db6db6db6db6c924924924#128,
      0xfedb6da5b6db6db6db6db6c924924924#128, 0x00000008000000000000000000000000#128} : Set Block) ∧
    {L : Block | Coll L 2 exN₁ exN₂}.ncard = 31 ∧ {L : Block | Coll L 4 exN₁ exN₂}.ncard = 30 ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 2 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 1 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    Disjoint {L : Block | Coll L 2 exN₁ exN₂} {L | Coll L 4 exN₁ exN₂} ∧
    (∀ r ∈ ({1, 2, 4} : Finset ℕ), ¬ Coll 0 r exN₁ exN₂) ∧ Coll 0 0 exN₁ exN₂ ∧
    (94 : ℝ) / 2 ^ 128 ≤
      probL (fun L => Coll L 0 exN₁ exN₂ ∨ Coll L 1 exN₁ exN₂ ∨ Coll L 2 exN₁ exN₂ ∨
        Coll L 4 exN₁ exN₂) ∧
    ∀ L : Block, ¬ Coll L 3 exN₁ exN₂ := by sorry

end IOM

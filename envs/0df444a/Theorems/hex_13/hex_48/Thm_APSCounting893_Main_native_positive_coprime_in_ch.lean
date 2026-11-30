-- Prove2me | Theorems.hex_13.hex_48.Thm_APSCounting893_Main_native_positive_coprime_in_ch
-- name    : APSCounting893.Main.native_positive_coprime_in_ch
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-30T06:33:51.345332+00:00
-- url     : https://prove2.me/theorems/13480aa8-8f37-5508-9114-6e8477397f5a
-- title:
--   Uniform positive-denominator and coprimality recognition for succinct integers
-- statement:
--   Let $n,m$ be total ordinary polynomial-time functions from binary words to nonnegative integers, represented in binary. Then the exact language
--   $$\{x:m(x)>0\text{ and }\gcd(n(x),m(x))=1\}$$
--   belongs to the fixed counting level $C_3P$.
--
--   The bound is uniform over all input lengths, and no assumption is placed on invalid or zero-denominator inputs. This provides a canonical rational-input check for the reduced-circuit sample language: the encoded denominator must be positive and coprime to the numerator magnitude.
-- source:
--   Agarwal–Hari–Pandey–Shukla, STOC 2027 submission #893, Section 3.4, printed p. 15, rational circuit encodings and coefficient bit access; Section 6.3 and Theorem 6.4, printed pp. 25–26, the sampled coefficient-language input interface. https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/893.pdf. This is an auxiliary canonical-input recognition result. The number-theoretic characterization uses Nat.gcd_dvd_left/right, Nat.gcd_le_right and Nat.gcd_pos_of_pos_right from Lean v4.33.1 Init/Data/Nat/Gcd.lean, https://github.com/leanprover/lean4/blob/v4.33.1/src/Init/Data/Nat/Gcd.lean.

import Definitions.hex_d4.hex_0b.Def_APSCounting893_Main_CountingHierarchy
import Definitions.hex_38.hex_2c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_BitString
set_option autoImplicit false
open APSCounting893.Main Turing.MultiTapeTM

theorem APSCounting893.Main.native_positive_coprime_in_ch (n m : Word → ℕ)
    (hn : ComputableTidilyInPolyTime n encBits encNat)
    (hm : ComputableTidilyInPolyTime m encBits encNat) :
    AtCHLevel 3 (fun x=>0 < m x ∧ Nat.Coprime (n x) (m x)) := by sorry

-- Prove2me | solution 1 for N4Code.linCode_ne_equiv_c0form_r1b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:15:00.630399+00:00
-- url     : https://prove2.me/submissions/8644203f-7905-47be-a82a-62de039b7f8c

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Theorems.hex_70.hex_f3.Thm_N4Code_linCode_equiv_sorted

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n b c k : ℕ} (hsum : 1 + b + c = n) (hsumk : k + 2 + k + (k - 1) = n)
    (hb : Odd b) (hc : Odd c) (hk : 2 ≤ k) :
    ¬ Equivalent (linCode 1 b c hsum) (linCode (k + 2) k (k - 1) hsumk) := by
  intro h
  have hs := linCode_equiv_sorted hsum hsumk h
  have hb1 : 1 ≤ b := by rcases hb with ⟨m, hm⟩; omega
  have hc1 : 1 ≤ c := by rcases hc with ⟨m, hm⟩; omega
  -- min: 1 vs k−1; max: max b c vs k+2; middle: n−max−1 vs k
  have hmin1 : min 1 (min b c) = 1 := by omega
  have hmax1 : max 1 (max b c) = max b c := by omega
  have hmineq : k - 1 = 1 := by
    have hm := hs.2.1
    have hkmin : min (k + 2) (min k (k - 1)) = k - 1 := by omega
    rw [hmin1, hkmin] at hm
    exact hm.symm
  have hk2 : k = 2 := by omega
  have hmaxeq : max b c = k + 2 := by
    have hm := hs.1
    have hmaxk : max (k + 2) (max k (k - 1)) = k + 2 := by omega
    rw [hmax1, hmaxk] at hm
    exact hm
  have hbc : b + c = 6 := by omega
  rcases hb with ⟨m, hm⟩
  rcases hc with ⟨m', hm'⟩
  omega
end N4Code

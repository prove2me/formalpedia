-- Prove2me | solution 1 for RamanujanPetersson.JLine.geomFrobH2c_onesClass_eq_smul_and_ne_zero_jLine
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T09:52:17.166047+00:00
-- url     : https://prove2.me/submissions/4c27568f-fbb3-4765-baf9-aec4379740b9

import Mathlib
import Definitions.hex_8f.hex_99.Def_RPLib_FX_JLine_003
set_option autoImplicit false

open RamanujanPetersson RamanujanPetersson.CurveCoh RamanujanPetersson.JLine

theorem solution
    (p : ℕ) [Fact p.Prime] {l : ℕ} [Fact l.Prime] {M : ℕ} [NeZero M]
    (hl : (l : ZMod p) ≠ 0) (hM : (M : ZMod p) ≠ 0) (hM3 : 3 ≤ M) (n : ℕ) (φ : Pi1 (Aj p) (Kj p)) :
    geomFrobH2c p ((Wsys (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 2).pi1Rep n) φ
        (onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n) =
      (p : (CoeffTower.zl l).Λ n) •
        onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ∧
    (¬ l ^ n ∣ Fintype.card (pmPtM (Kj p) (Ej p) (isUnit_natCast p M hM) hM3).R →
      onesClass (Kj p) (Ej p) (isUnit_natCast p l hl) (isUnit_natCast p M hM) hM3 p n ≠ 0) := by
  exact jline_H2_k2 p hl hM hM3 n φ

-- Prove2me | solution 1 for DynApproxIdx.Main.native_scheduled_narrow_fits_parse_scale
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T01:54:28.578708+00:00
-- url     : https://prove2.me/submissions/4ba7a4a9-3abb-464d-b0b6-1448eae9c755

import Definitions.hex_75.hex_72.Def_DynApproxIdx_Main_NativeScheduledNarrowFitsParseScale

open DynApproxIdx.Main NativeScheduledNarrowFitsParseScale FixedScaleController

theorem solution : NativeScheduledNarrowFitsParseScale.Spec := by
  intro b s power H rawNew j n hs hp hraw hH hj hn
  have hpow : s+3 ≤ (s+3)^power := by
    cases power with
    | zero => omega
    | succ power =>
      rw [Nat.pow_succ]
      have hbase : 1 ≤ s+3 := by omega
      have hpowbase : 1 ≤ (s+3)^power := Nat.one_le_pow power (s+3) (by omega)
      nlinarith [hpowbase]
  have hj' : j ≤ 6*(b+16)*s := by omega
  have hn' : n ≤ 3+12*(b+16)*s := by
    calc
      n ≤ rawNew+2*j+2 := hn
      _ ≤ 1+2*(6*(b+16)*s)+2 := by omega
      _ = 3+12*(b+16)*s := by ring
  have hfactor : 5*(256+60*(b+16)*s) ≤ arenaSize b power s := by
    have hbase : 5 ≤ (s+3)^power := by omega
    dsimp [arenaSize]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left (256+60*(b+16)*s) hbase
  dsimp [arenaSize] at hfactor ⊢
  nlinarith [hn', hfactor]

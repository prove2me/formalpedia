-- Prove2me | solution 1 for MitoTwoBandCubicHopfieldCert.dark_leakage_monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:26:31.479399+00:00
-- url     : https://prove2.me/submissions/153e1f54-737b-4bc5-9242-834c406cf5bd

import Definitions.hex_ce.hex_95.Def_MitoTwoBandCubicHopfieldCert_90TT9X

open MitoTwoBandCubicHopfieldCert

theorem solution (sa sb ga gb : Int)
    (hsa : 0 <= sa) (hsle : sa <= sb) (hgb : 0 < gb) (hgle : gb <= ga) :
    (sa * sa) * (gb * gb) <= (sb * sb) * (ga * ga) := by
  have hs1 : sa * gb <= sb * gb := Int.mul_le_mul_of_nonneg_right hsle (by omega)
  have hs2 : sb * gb <= sb * ga := Int.mul_le_mul_of_nonneg_left hgle (by omega)
  have hcomb : sa * gb <= sb * ga := by omega
  have hp : 0 <= sa * gb := Int.mul_nonneg hsa (by omega)
  have hq : 0 <= sb * ga := by omega
  have m1 : (sa * gb) * (sa * gb) <= (sa * gb) * (sb * ga) :=
    Int.mul_le_mul_of_nonneg_left hcomb hp
  have m2 : (sa * gb) * (sb * ga) <= (sb * ga) * (sb * ga) :=
    Int.mul_le_mul_of_nonneg_right hcomb hq
  have hL : (sa * gb) * (sa * gb) = (sa * sa) * (gb * gb) := by ac_rfl
  have hR : (sb * ga) * (sb * ga) = (sb * sb) * (ga * ga) := by ac_rfl
  omega

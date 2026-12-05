-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_s46
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-05T13:54:43.05948+00:00
-- url     : https://prove2.me/submissions/30dab605-2127-41b4-bca2-3cb826b60e67

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_bf.hex_b1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2251
import Theorems.hex_87.hex_d5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2252
import Theorems.hex_bd.hex_05.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2253
import Theorems.hex_0a.hex_42.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2254
import Theorems.hex_f4.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2255
import Theorems.hex_78.hex_8d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2256
import Theorems.hex_c3.hex_57.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2257
import Theorems.hex_dc.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2258
import Theorems.hex_7c.hex_81.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2259
import Theorems.hex_97.hex_9e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2260
import Theorems.hex_5c.hex_cb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2261
import Theorems.hex_4b.hex_aa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2262
import Theorems.hex_71.hex_fd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2263
import Theorems.hex_97.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2264
import Theorems.hex_28.hex_43.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2265
import Theorems.hex_6d.hex_ab.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2266
import Theorems.hex_50.hex_e2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2267
import Theorems.hex_30.hex_fb.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2268
import Theorems.hex_3d.hex_7d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2269
import Theorems.hex_39.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2270
import Theorems.hex_70.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2271
import Theorems.hex_40.hex_10.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2272
import Theorems.hex_fe.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2273
import Theorems.hex_d2.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2274
import Theorems.hex_3c.hex_f1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2275
import Theorems.hex_c2.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2276
import Theorems.hex_3a.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2277
import Theorems.hex_ed.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2278
import Theorems.hex_c4.hex_26.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2279
import Theorems.hex_65.hex_15.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2280
import Theorems.hex_c6.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2281
import Theorems.hex_10.hex_c9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2282
import Theorems.hex_83.hex_5d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2283
import Theorems.hex_48.hex_da.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2284
import Theorems.hex_f8.hex_9a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2285
import Theorems.hex_a4.hex_4f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2286
import Theorems.hex_18.hex_e7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2287
import Theorems.hex_3c.hex_a8.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2288
import Theorems.hex_b3.hex_cc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2289
import Theorems.hex_a6.hex_8a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2290
import Theorems.hex_50.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2291
import Theorems.hex_bd.hex_59.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2292
import Theorems.hex_34.hex_54.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2293
import Theorems.hex_f1.hex_39.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2294
import Theorems.hex_24.hex_fa.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2295
import Theorems.hex_57.hex_7a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2296
import Theorems.hex_4d.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2297
import Theorems.hex_92.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2298
import Theorems.hex_f6.hex_83.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2299
import Theorems.hex_db.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2300

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_s46` (blocks [50626500, 50627000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50626500 <= b) (hhi : b < 50627000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50626750 with h24 | h24
  · rcases Nat.lt_or_ge b 50626630 with h12 | h12
    · rcases Nat.lt_or_ge b 50626570 with h6 | h6
      · rcases Nat.lt_or_ge b 50626540 with h3 | h3
        · rcases Nat.lt_or_ge b 50626520 with h1 | h1
          · rcases Nat.lt_or_ge b 50626510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2251 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2252 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50626530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2253 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2254 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626560 with h5 | h5
          · rcases Nat.lt_or_ge b 50626550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2255 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2256 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2257 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50626600 with h9 | h9
        · rcases Nat.lt_or_ge b 50626590 with h8 | h8
          · rcases Nat.lt_or_ge b 50626580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2258 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2259 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2260 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626620 with h11 | h11
          · rcases Nat.lt_or_ge b 50626610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2261 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2262 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2263 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50626690 with h18 | h18
      · rcases Nat.lt_or_ge b 50626660 with h15 | h15
        · rcases Nat.lt_or_ge b 50626650 with h14 | h14
          · rcases Nat.lt_or_ge b 50626640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2264 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2265 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2266 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626680 with h17 | h17
          · rcases Nat.lt_or_ge b 50626670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2267 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2268 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2269 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50626720 with h21 | h21
        · rcases Nat.lt_or_ge b 50626710 with h20 | h20
          · rcases Nat.lt_or_ge b 50626700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2270 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2271 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2272 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626740 with h23 | h23
          · rcases Nat.lt_or_ge b 50626730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2273 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2274 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2275 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50626880 with h37 | h37
    · rcases Nat.lt_or_ge b 50626820 with h31 | h31
      · rcases Nat.lt_or_ge b 50626790 with h28 | h28
        · rcases Nat.lt_or_ge b 50626770 with h26 | h26
          · rcases Nat.lt_or_ge b 50626760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2276 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2277 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50626780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2278 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2279 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626810 with h30 | h30
          · rcases Nat.lt_or_ge b 50626800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2280 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2281 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2282 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50626850 with h34 | h34
        · rcases Nat.lt_or_ge b 50626840 with h33 | h33
          · rcases Nat.lt_or_ge b 50626830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2283 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2284 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2285 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626870 with h36 | h36
          · rcases Nat.lt_or_ge b 50626860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2286 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2287 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2288 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50626940 with h43 | h43
      · rcases Nat.lt_or_ge b 50626910 with h40 | h40
        · rcases Nat.lt_or_ge b 50626900 with h39 | h39
          · rcases Nat.lt_or_ge b 50626890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2289 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2290 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2291 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626930 with h42 | h42
          · rcases Nat.lt_or_ge b 50626920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2292 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2293 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2294 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50626970 with h46 | h46
        · rcases Nat.lt_or_ge b 50626960 with h45 | h45
          · rcases Nat.lt_or_ge b 50626950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2295 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2296 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2297 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50626990 with h48 | h48
          · rcases Nat.lt_or_ge b 50626980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2298 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2299 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp13_k2300 b hb (by omega) (by omega)

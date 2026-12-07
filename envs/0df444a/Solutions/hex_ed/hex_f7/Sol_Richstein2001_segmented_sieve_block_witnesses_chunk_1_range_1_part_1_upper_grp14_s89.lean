-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s89
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-06T08:06:29.492982+00:00
-- url     : https://prove2.me/submissions/fb0b81b9-c673-40de-aecd-ecbe5a226e91

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_0e.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4401
import Theorems.hex_6f.hex_cf.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4402
import Theorems.hex_85.hex_40.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4403
import Theorems.hex_7e.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4404
import Theorems.hex_d5.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4405
import Theorems.hex_5e.hex_16.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4406
import Theorems.hex_5d.hex_77.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4407
import Theorems.hex_73.hex_79.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4408
import Theorems.hex_fc.hex_49.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4409
import Theorems.hex_a4.hex_dc.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4410
import Theorems.hex_be.hex_86.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4411
import Theorems.hex_f7.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4412
import Theorems.hex_9d.hex_f0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4413
import Theorems.hex_f9.hex_96.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4414
import Theorems.hex_ab.hex_0b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4415
import Theorems.hex_8d.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4416
import Theorems.hex_b5.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4417
import Theorems.hex_39.hex_20.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4418
import Theorems.hex_da.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4419
import Theorems.hex_62.hex_e5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4420
import Theorems.hex_f0.hex_f5.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4421
import Theorems.hex_49.hex_92.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4422
import Theorems.hex_9c.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4423
import Theorems.hex_bb.hex_91.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4424
import Theorems.hex_23.hex_2d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4425
import Theorems.hex_30.hex_93.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4426
import Theorems.hex_69.hex_b7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4427
import Theorems.hex_9f.hex_56.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4428
import Theorems.hex_94.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4429
import Theorems.hex_a1.hex_19.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4430
import Theorems.hex_7e.hex_74.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4431
import Theorems.hex_e8.hex_c6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4432
import Theorems.hex_c3.hex_3c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4433
import Theorems.hex_e4.hex_51.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4434
import Theorems.hex_44.hex_66.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4435
import Theorems.hex_46.hex_09.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4436
import Theorems.hex_fe.hex_f7.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4437
import Theorems.hex_bd.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4438
import Theorems.hex_5e.hex_f3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4439
import Theorems.hex_3c.hex_1f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4440
import Theorems.hex_af.hex_06.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4441
import Theorems.hex_5a.hex_48.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4442
import Theorems.hex_90.hex_b9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4443
import Theorems.hex_04.hex_3a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4444
import Theorems.hex_45.hex_3e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4445
import Theorems.hex_2e.hex_01.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4446
import Theorems.hex_98.hex_6c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4447
import Theorems.hex_cd.hex_e4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4448
import Theorems.hex_49.hex_8b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4449
import Theorems.hex_cf.hex_99.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4450

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_s89` (blocks [50697500, 50698000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50697500 <= b) (hhi : b < 50698000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50697750 with h24 | h24
  · rcases Nat.lt_or_ge b 50697630 with h12 | h12
    · rcases Nat.lt_or_ge b 50697570 with h6 | h6
      · rcases Nat.lt_or_ge b 50697540 with h3 | h3
        · rcases Nat.lt_or_ge b 50697520 with h1 | h1
          · rcases Nat.lt_or_ge b 50697510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4401 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4402 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50697530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4403 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4404 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697560 with h5 | h5
          · rcases Nat.lt_or_ge b 50697550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4405 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4406 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4407 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50697600 with h9 | h9
        · rcases Nat.lt_or_ge b 50697590 with h8 | h8
          · rcases Nat.lt_or_ge b 50697580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4408 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4409 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4410 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697620 with h11 | h11
          · rcases Nat.lt_or_ge b 50697610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4411 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4412 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4413 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50697690 with h18 | h18
      · rcases Nat.lt_or_ge b 50697660 with h15 | h15
        · rcases Nat.lt_or_ge b 50697650 with h14 | h14
          · rcases Nat.lt_or_ge b 50697640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4414 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4415 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4416 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697680 with h17 | h17
          · rcases Nat.lt_or_ge b 50697670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4417 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4418 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4419 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50697720 with h21 | h21
        · rcases Nat.lt_or_ge b 50697710 with h20 | h20
          · rcases Nat.lt_or_ge b 50697700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4420 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4421 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4422 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697740 with h23 | h23
          · rcases Nat.lt_or_ge b 50697730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4423 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4424 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4425 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50697880 with h37 | h37
    · rcases Nat.lt_or_ge b 50697820 with h31 | h31
      · rcases Nat.lt_or_ge b 50697790 with h28 | h28
        · rcases Nat.lt_or_ge b 50697770 with h26 | h26
          · rcases Nat.lt_or_ge b 50697760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4426 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4427 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50697780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4428 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4429 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697810 with h30 | h30
          · rcases Nat.lt_or_ge b 50697800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4430 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4431 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4432 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50697850 with h34 | h34
        · rcases Nat.lt_or_ge b 50697840 with h33 | h33
          · rcases Nat.lt_or_ge b 50697830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4433 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4434 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4435 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697870 with h36 | h36
          · rcases Nat.lt_or_ge b 50697860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4436 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4437 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4438 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50697940 with h43 | h43
      · rcases Nat.lt_or_ge b 50697910 with h40 | h40
        · rcases Nat.lt_or_ge b 50697900 with h39 | h39
          · rcases Nat.lt_or_ge b 50697890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4439 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4440 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4441 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697930 with h42 | h42
          · rcases Nat.lt_or_ge b 50697920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4442 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4443 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4444 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50697970 with h46 | h46
        · rcases Nat.lt_or_ge b 50697960 with h45 | h45
          · rcases Nat.lt_or_ge b 50697950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4445 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4446 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4447 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50697990 with h48 | h48
          · rcases Nat.lt_or_ge b 50697980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4448 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4449 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp14_k4450 b hb (by omega) (by omega)

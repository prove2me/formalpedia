-- Prove2me | solution 1 for Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_s84
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-01T16:20:28.284389+00:00
-- url     : https://prove2.me/submissions/1adc83bf-0b75-4756-a18f-bb71d73559fe

import Definitions.hex_66.hex_ac.Def_GoldbachSieve
import Mathlib.Algebra.Ring.Parity
import Theorems.hex_50.hex_58.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4151
import Theorems.hex_c1.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4152
import Theorems.hex_2e.hex_5b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4153
import Theorems.hex_80.hex_a2.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4154
import Theorems.hex_a0.hex_18.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4155
import Theorems.hex_25.hex_a0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4156
import Theorems.hex_7d.hex_ae.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4157
import Theorems.hex_07.hex_f9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4158
import Theorems.hex_0a.hex_7b.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4159
import Theorems.hex_2d.hex_ef.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4160
import Theorems.hex_38.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4161
import Theorems.hex_50.hex_c3.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4162
import Theorems.hex_af.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4163
import Theorems.hex_77.hex_a9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4164
import Theorems.hex_70.hex_a6.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4165
import Theorems.hex_b5.hex_94.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4166
import Theorems.hex_0d.hex_b4.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4167
import Theorems.hex_20.hex_6f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4168
import Theorems.hex_1a.hex_1a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4169
import Theorems.hex_d8.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4170
import Theorems.hex_a7.hex_de.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4171
import Theorems.hex_07.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4172
import Theorems.hex_90.hex_75.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4173
import Theorems.hex_25.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4174
import Theorems.hex_7b.hex_ba.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4175
import Theorems.hex_e4.hex_e9.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4176
import Theorems.hex_c1.hex_d0.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4177
import Theorems.hex_41.hex_95.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4178
import Theorems.hex_81.hex_73.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4179
import Theorems.hex_25.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4180
import Theorems.hex_b8.hex_35.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4181
import Theorems.hex_88.hex_7c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4182
import Theorems.hex_2e.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4183
import Theorems.hex_0c.hex_9c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4184
import Theorems.hex_e5.hex_31.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4185
import Theorems.hex_33.hex_46.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4186
import Theorems.hex_65.hex_67.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4187
import Theorems.hex_43.hex_4e.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4188
import Theorems.hex_cd.hex_63.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4189
import Theorems.hex_70.hex_4c.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4190
import Theorems.hex_de.hex_dd.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4191
import Theorems.hex_8c.hex_2f.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4192
import Theorems.hex_ea.hex_6a.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4193
import Theorems.hex_f7.hex_78.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4194
import Theorems.hex_a8.hex_21.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4195
import Theorems.hex_99.hex_69.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4196
import Theorems.hex_77.hex_27.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4197
import Theorems.hex_9f.hex_47.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4198
import Theorems.hex_55.hex_d1.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4199
import Theorems.hex_21.hex_6d.Thm_Richstein2001_segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4200

/-! Reduction of `Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_s84` (blocks [50150500, 50151000)) to 50 contiguous children; a balanced case split on b selects the child, whose statement is the parent's with only the hlo / hhi bounds changed. -/

theorem solution (b : Nat) (hb : b < 400000001)
    (hlo : 50150500 <= b) (hhi : b < 50151000) :
    forall (n : Nat), Membership.mem ((Finset.Icc (max 4 (b * 1000000))
      (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1))).filter (fun n => Even n)) n ->
      exists (p : Nat), Membership.mem ((Finset.Icc 2 5569).filter Nat.Prime) p /\
        exists (q : Nat), Membership.mem (GoldbachSieve.survivors (b * 1000000 - 5569)
          (min (4 * 10 ^ 14) ((b + 1) * 1000000 - 1)) 20000000) q /\
          n = p + q := by
  rcases Nat.lt_or_ge b 50150750 with h24 | h24
  · rcases Nat.lt_or_ge b 50150630 with h12 | h12
    · rcases Nat.lt_or_ge b 50150570 with h6 | h6
      · rcases Nat.lt_or_ge b 50150540 with h3 | h3
        · rcases Nat.lt_or_ge b 50150520 with h1 | h1
          · rcases Nat.lt_or_ge b 50150510 with h0 | h0
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4151 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4152 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50150530 with h2 | h2
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4153 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4154 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150560 with h5 | h5
          · rcases Nat.lt_or_ge b 50150550 with h4 | h4
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4155 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4156 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4157 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50150600 with h9 | h9
        · rcases Nat.lt_or_ge b 50150590 with h8 | h8
          · rcases Nat.lt_or_ge b 50150580 with h7 | h7
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4158 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4159 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4160 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150620 with h11 | h11
          · rcases Nat.lt_or_ge b 50150610 with h10 | h10
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4161 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4162 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4163 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50150690 with h18 | h18
      · rcases Nat.lt_or_ge b 50150660 with h15 | h15
        · rcases Nat.lt_or_ge b 50150650 with h14 | h14
          · rcases Nat.lt_or_ge b 50150640 with h13 | h13
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4164 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4165 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4166 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150680 with h17 | h17
          · rcases Nat.lt_or_ge b 50150670 with h16 | h16
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4167 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4168 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4169 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50150720 with h21 | h21
        · rcases Nat.lt_or_ge b 50150710 with h20 | h20
          · rcases Nat.lt_or_ge b 50150700 with h19 | h19
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4170 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4171 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4172 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150740 with h23 | h23
          · rcases Nat.lt_or_ge b 50150730 with h22 | h22
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4173 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4174 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4175 b hb (by omega) (by omega)
  · rcases Nat.lt_or_ge b 50150880 with h37 | h37
    · rcases Nat.lt_or_ge b 50150820 with h31 | h31
      · rcases Nat.lt_or_ge b 50150790 with h28 | h28
        · rcases Nat.lt_or_ge b 50150770 with h26 | h26
          · rcases Nat.lt_or_ge b 50150760 with h25 | h25
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4176 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4177 b hb (by omega) (by omega)
          · rcases Nat.lt_or_ge b 50150780 with h27 | h27
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4178 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4179 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150810 with h30 | h30
          · rcases Nat.lt_or_ge b 50150800 with h29 | h29
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4180 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4181 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4182 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50150850 with h34 | h34
        · rcases Nat.lt_or_ge b 50150840 with h33 | h33
          · rcases Nat.lt_or_ge b 50150830 with h32 | h32
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4183 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4184 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4185 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150870 with h36 | h36
          · rcases Nat.lt_or_ge b 50150860 with h35 | h35
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4186 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4187 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4188 b hb (by omega) (by omega)
    · rcases Nat.lt_or_ge b 50150940 with h43 | h43
      · rcases Nat.lt_or_ge b 50150910 with h40 | h40
        · rcases Nat.lt_or_ge b 50150900 with h39 | h39
          · rcases Nat.lt_or_ge b 50150890 with h38 | h38
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4189 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4190 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4191 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150930 with h42 | h42
          · rcases Nat.lt_or_ge b 50150920 with h41 | h41
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4192 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4193 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4194 b hb (by omega) (by omega)
      · rcases Nat.lt_or_ge b 50150970 with h46 | h46
        · rcases Nat.lt_or_ge b 50150960 with h45 | h45
          · rcases Nat.lt_or_ge b 50150950 with h44 | h44
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4195 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4196 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4197 b hb (by omega) (by omega)
        · rcases Nat.lt_or_ge b 50150990 with h48 | h48
          · rcases Nat.lt_or_ge b 50150980 with h47 | h47
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4198 b hb (by omega) (by omega)
            · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4199 b hb (by omega) (by omega)
          · exact Richstein2001.segmented_sieve_block_witnesses_chunk_1_range_1_part_1_upper_grp03_k4200 b hb (by omega) (by omega)

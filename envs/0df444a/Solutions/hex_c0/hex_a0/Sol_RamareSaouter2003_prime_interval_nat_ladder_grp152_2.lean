-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp152
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:02.461289+00:00
-- url     : https://prove2.me/submissions/36065381-9293-4ae2-a711-95cd00b62e13

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_06.hex_c8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07542
import Theorems.hex_bd.hex_8a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07543
import Theorems.hex_b6.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07544
import Theorems.hex_ff.hex_28.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07545
import Theorems.hex_6f.hex_8b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07546
import Theorems.hex_87.hex_82.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07547
import Theorems.hex_f0.hex_3b.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07548
import Theorems.hex_9e.hex_92.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07549
import Theorems.hex_e7.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07550
import Theorems.hex_77.hex_0c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07551
import Theorems.hex_e1.hex_ba.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07552
import Theorems.hex_46.hex_02.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07553
import Theorems.hex_9a.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07554
import Theorems.hex_3b.hex_4e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07555
import Theorems.hex_07.hex_72.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07556
import Theorems.hex_63.hex_50.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07557
import Theorems.hex_55.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07558
import Theorems.hex_f8.hex_ac.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07559
import Theorems.hex_1a.hex_13.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07560
import Theorems.hex_33.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07561
import Theorems.hex_75.hex_34.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07562
import Theorems.hex_36.hex_9c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07563
import Theorems.hex_e0.hex_21.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07564
import Theorems.hex_1e.hex_67.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07565
import Theorems.hex_b5.hex_94.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07566
import Theorems.hex_f1.hex_b9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07567
import Theorems.hex_32.hex_c0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07568
import Theorems.hex_3f.hex_1e.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07569
import Theorems.hex_a9.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07570
import Theorems.hex_5f.hex_90.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07571
import Theorems.hex_cb.hex_e3.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07572
import Theorems.hex_f3.hex_cf.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07573
import Theorems.hex_e3.hex_c7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07574
import Theorems.hex_91.hex_03.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07575
import Theorems.hex_4c.hex_05.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07576
import Theorems.hex_f7.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07577
import Theorems.hex_ea.hex_9a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07578
import Theorems.hex_5e.hex_64.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07579
import Theorems.hex_5e.hex_e2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07580
import Theorems.hex_75.hex_ca.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07581
import Theorems.hex_95.hex_df.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07582
import Theorems.hex_b1.hex_c1.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07583
import Theorems.hex_d0.hex_dc.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07584
import Theorems.hex_a7.hex_85.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07585
import Theorems.hex_7e.hex_ee.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07586
import Theorems.hex_c1.hex_37.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07587
import Theorems.hex_d2.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07588
import Theorems.hex_72.hex_71.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07589
import Theorems.hex_88.hex_1a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c07590

theorem solution (n : Nat)
    (hn : 4101353957833713881 < n) (hupper : n <= 4710784340673854327) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_4389310389176930827 : n ≤ 4389310389176930827 then
    if h_4242890076460945631 : n ≤ 4242890076460945631 then
      if h_4171521715988451481 : n ≤ 4171521715988451481 then
        if h_4136289018368522989 : n ≤ 4136289018368522989 then
          if h_4112966068480500767 : n ≤ 4112966068480500767 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07542 n (by omega) (by omega)
          else
            if h_4124611004666130701 : n ≤ 4124611004666130701 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07543 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07544 n (by omega) (by omega)
        else
          if h_4148000045733545179 : n ≤ 4148000045733545179 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07545 n (by omega) (by omega)
          else
            if h_4159744209706156913 : n ≤ 4159744209706156913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07546 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07547 n (by omega) (by omega)
      else
        if h_4207054584059092769 : n ≤ 4207054584059092769 then
          if h_4183332532328885539 : n ≤ 4183332532328885539 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07548 n (by omega) (by omega)
          else
            if h_4195176791237931913 : n ≤ 4195176791237931913 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07549 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07550 n (by omega) (by omega)
        else
          if h_4218966047816865211 : n ≤ 4218966047816865211 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07551 n (by omega) (by omega)
          else
            if h_4230911155093670239 : n ≤ 4230911155093670239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07552 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07553 n (by omega) (by omega)
    else
      if h_4315479254459039357 : n ≤ 4315479254459039357 then
        if h_4279030837711759999 : n ≤ 4279030837711759999 then
          if h_4254902916159120551 : n ≤ 4254902916159120551 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07554 n (by omega) (by omega)
          else
            if h_4266949833191165413 : n ≤ 4266949833191165413 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07555 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07556 n (by omega) (by omega)
        else
          if h_4291145869627278391 : n ≤ 4291145869627278391 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07557 n (by omega) (by omega)
          else
            if h_4303295382529273901 : n ≤ 4303295382529273901 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07558 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07559 n (by omega) (by omega)
      else
        if h_4352238367446553919 : n ≤ 4352238367446553919 then
          if h_4327697695722371227 : n ≤ 4327697695722371227 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07560 n (by omega) (by omega)
          else
            if h_4339950708901115731 : n ≤ 4339950708901115731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07561 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07562 n (by omega) (by omega)
        else
          if h_4364560828183790687 : n ≤ 4364560828183790687 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07563 n (by omega) (by omega)
          else
            if h_4376918060334370687 : n ≤ 4376918060334370687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07564 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07565 n (by omega) (by omega)
  else
    if h_4540783600801344271 : n ≤ 4540783600801344271 then
      if h_4464404724495535583 : n ≤ 4464404724495535583 then
        if h_4426698386041792967 : n ≤ 4426698386041792967 then
          if h_4401737855531127907 : n ≤ 4401737855531127907 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07566 n (by omega) (by omega)
          else
            if h_4414200483491061451 : n ≤ 4414200483491061451 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07567 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07568 n (by omega) (by omega)
        else
          if h_4439231637632945203 : n ≤ 4439231637632945203 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07569 n (by omega) (by omega)
          else
            if h_4451800439940649547 : n ≤ 4451800439940649547 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07570 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07571 n (by omega) (by omega)
      else
        if h_4502432082410252401 : n ≤ 4502432082410252401 then
          if h_4477044676845044033 : n ≤ 4477044676845044033 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07572 n (by omega) (by omega)
          else
            if h_4489720538055618449 : n ≤ 4489720538055618449 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07573 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07574 n (by omega) (by omega)
        else
          if h_4515179824106243191 : n ≤ 4515179824106243191 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07575 n (by omega) (by omega)
          else
            if h_4527963562636296443 : n ≤ 4527963562636296443 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07576 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07577 n (by omega) (by omega)
    else
      if h_4618469564847118361 : n ≤ 4618469564847118361 then
        if h_4579461822199682827 : n ≤ 4579461822199682827 then
          if h_4553639947356443113 : n ≤ 4553639947356443113 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07578 n (by omega) (by omega)
          else
            if h_4566532700566832813 : n ≤ 4566532700566832813 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07579 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07580 n (by omega) (by omega)
        else
          if h_4592427676583680957 : n ≤ 4592427676583680957 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07581 n (by omega) (by omega)
          else
            if h_4605430225723863253 : n ≤ 4605430225723863253 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07582 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07583 n (by omega) (by omega)
      else
        if h_4657809452107481893 : n ≤ 4657809452107481893 then
          if h_4631545707296787943 : n ≤ 4631545707296787943 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c07584 n (by omega) (by omega)
          else
            if h_4644658993945219307 : n ≤ 4644658993945219307 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07585 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07586 n (by omega) (by omega)
        else
          if h_4684221895239978631 : n ≤ 4684221895239978631 then
            if h_4670997017616457271 : n ≤ 4670997017616457271 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07587 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07588 n (by omega) (by omega)
          else
            if h_4697484332839106363 : n ≤ 4697484332839106363 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c07589 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c07590 n (by omega) (by omega)

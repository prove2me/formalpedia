-- Prove2me | solution 2 for RamareSaouter2003.prime_interval_nat_ladder_grp136
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-15T05:15:20.216465+00:00
-- url     : https://prove2.me/submissions/a27ebd8c-1c21-4a1a-bc57-c6a943ce1d66

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Theorems.hex_30.hex_1d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06751
import Theorems.hex_46.hex_06.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06752
import Theorems.hex_11.hex_bd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06753
import Theorems.hex_1f.hex_8f.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06754
import Theorems.hex_52.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06755
import Theorems.hex_ff.hex_4a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06756
import Theorems.hex_f0.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06757
import Theorems.hex_fc.hex_de.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06758
import Theorems.hex_97.hex_40.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06759
import Theorems.hex_4b.hex_1c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06760
import Theorems.hex_15.hex_77.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06761
import Theorems.hex_94.hex_f9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06762
import Theorems.hex_97.hex_da.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06763
import Theorems.hex_30.hex_e4.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06764
import Theorems.hex_b7.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06765
import Theorems.hex_1e.hex_a2.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06766
import Theorems.hex_17.hex_36.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06767
import Theorems.hex_98.hex_dd.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06768
import Theorems.hex_71.hex_fa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06769
import Theorems.hex_ae.hex_4c.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06770
import Theorems.hex_5c.hex_b7.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06771
import Theorems.hex_9d.hex_a9.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06772
import Theorems.hex_64.hex_33.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06773
import Theorems.hex_09.hex_66.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06774
import Theorems.hex_fa.hex_3a.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06775
import Theorems.hex_c4.hex_81.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06776
import Theorems.hex_49.hex_48.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06777
import Theorems.hex_31.hex_23.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06778
import Theorems.hex_0a.hex_76.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06779
import Theorems.hex_90.hex_17.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06780
import Theorems.hex_62.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06781
import Theorems.hex_6f.hex_f0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06782
import Theorems.hex_e6.hex_69.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06783
import Theorems.hex_73.hex_2d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06784
import Theorems.hex_0c.hex_f8.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06785
import Theorems.hex_f6.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06786
import Theorems.hex_63.hex_56.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06787
import Theorems.hex_5e.hex_78.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06788
import Theorems.hex_45.hex_43.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06789
import Theorems.hex_77.hex_6d.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06790
import Theorems.hex_98.hex_f6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06791
import Theorems.hex_6f.hex_fe.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06792
import Theorems.hex_70.hex_ed.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06793
import Theorems.hex_ac.hex_ff.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06794
import Theorems.hex_f5.hex_b6.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06795
import Theorems.hex_cb.hex_14.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06796
import Theorems.hex_2e.hex_b0.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06797
import Theorems.hex_52.hex_15.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06798
import Theorems.hex_e1.hex_aa.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06799
import Theorems.hex_56.hex_74.Thm_RamareSaouter2003_prime_interval_nat_ladder_c06800

theorem solution (n : Nat)
    (hn : 438210345612193751 < n) (hupper : n <= 504749525047989457) :
    Exists fun p : Nat => p.Prime /\
      (n : Real) * (1 - 1 / 28314000) < (p : Real) /\ (p : Real) < (n : Real) := by
  if h_470304712968160199 : n ≤ 470304712968160199 then
    if h_453332697891017573 : n ≤ 453332697891017573 then
      if h_445707391599062893 : n ≤ 445707391599062893 then
        if h_441942951290012527 : n ≤ 441942951290012527 then
          if h_439451021295422791 : n ≤ 439451021295422791 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06751 n (by omega) (by omega)
          else
            if h_440695222036574137 : n ≤ 440695222036574137 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06752 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06753 n (by omega) (by omega)
        else
          if h_443194212477917861 : n ≤ 443194212477917861 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06754 n (by omega) (by omega)
          else
            if h_444449021202680297 : n ≤ 444449021202680297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06755 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06756 n (by omega) (by omega)
      else
        if h_449503857877253827 : n ≤ 449503857877253827 then
          if h_446969288580411347 : n ≤ 446969288580411347 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06757 n (by omega) (by omega)
          else
            if h_448234791747076889 : n ≤ 448234791747076889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06758 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06759 n (by omega) (by omega)
        else
          if h_450776530745112601 : n ≤ 450776530745112601 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06760 n (by omega) (by omega)
          else
            if h_452052816792460489 : n ≤ 452052816792460489 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06761 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06762 n (by omega) (by omega)
    else
      if h_461088465622220063 : n ≤ 461088465622220063 then
        if h_457194138853678399 : n ≤ 457194138853678399 then
          if h_454616198153284619 : n ≤ 454616198153284619 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06763 n (by omega) (by omega)
          else
            if h_455903342524555297 : n ≤ 455903342524555297 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06764 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06765 n (by omega) (by omega)
        else
          if h_458488561011800603 : n ≤ 458488561011800603 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06766 n (by omega) (by omega)
          else
            if h_459786669581952989 : n ≤ 459786669581952989 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06767 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06768 n (by omega) (by omega)
      else
        if h_465015975210484567 : n ≤ 465015975210484567 then
          if h_462393944724790877 : n ≤ 462393944724790877 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06769 n (by omega) (by omega)
          else
            if h_463703094258969343 : n ≤ 463703094258969343 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06770 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06771 n (by omega) (by omega)
        else
          if h_467652860470527049 : n ≤ 467652860470527049 then
            if h_466332566720647687 : n ≤ 466332566720647687 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06772 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06773 n (by omega) (by omega)
          else
            if h_468976912059197111 : n ≤ 468976912059197111 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06774 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06775 n (by omega) (by omega)
  else
    if h_486534629435624621 : n ≤ 486534629435624621 then
      if h_478350849472311863 : n ≤ 478350849472311863 then
        if h_474310730574080683 : n ≤ 474310730574080683 then
          if h_471636283732409017 : n ≤ 471636283732409017 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06776 n (by omega) (by omega)
          else
            if h_472971603228447889 : n ≤ 472971603228447889 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06777 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06778 n (by omega) (by omega)
        else
          if h_475653647518047517 : n ≤ 475653647518047517 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06779 n (by omega) (by omega)
          else
            if h_477000330467961763 : n ≤ 477000330467961763 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06780 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06781 n (by omega) (by omega)
      else
        if h_482425363337295449 : n ≤ 482425363337295449 then
          if h_479705205861394397 : n ≤ 479705205861394397 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06782 n (by omega) (by omega)
          else
            if h_481063357714801387 : n ≤ 481063357714801387 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06783 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06784 n (by omega) (by omega)
        else
          if h_483791254308158759 : n ≤ 483791254308158759 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06785 n (by omega) (by omega)
          else
            if h_485161009666059569 : n ≤ 485161009666059569 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06786 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06787 n (by omega) (by omega)
    else
      if h_494858431815761327 : n ≤ 494858431815761327 then
        if h_490678872347699291 : n ≤ 490678872347699291 then
          if h_487912129985540189 : n ≤ 487912129985540189 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06788 n (by omega) (by omega)
          else
            if h_489293544790350731 : n ≤ 489293544790350731 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06789 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06790 n (by omega) (by omega)
        else
          if h_492068121043580951 : n ≤ 492068121043580951 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06791 n (by omega) (by omega)
          else
            if h_493461297709027457 : n ≤ 493461297709027457 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06792 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06793 n (by omega) (by omega)
      else
        if h_499073448055941769 : n ≤ 499073448055941769 then
          if h_496259493671394781 : n ≤ 496259493671394781 then
            exact RamareSaouter2003.prime_interval_nat_ladder_c06794 n (by omega) (by omega)
          else
            if h_497664542442558787 : n ≤ 497664542442558787 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06795 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06796 n (by omega) (by omega)
        else
          if h_501903457021518427 : n ≤ 501903457021518427 then
            if h_500486456307300877 : n ≤ 500486456307300877 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06797 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06798 n (by omega) (by omega)
          else
            if h_503324461481009239 : n ≤ 503324461481009239 then
              exact RamareSaouter2003.prime_interval_nat_ladder_c06799 n (by omega) (by omega)
            else
              exact RamareSaouter2003.prime_interval_nat_ladder_c06800 n (by omega) (by omega)

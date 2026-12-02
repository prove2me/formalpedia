-- Prove2me | solution 1 for syracuse_descent_residual_seven_mod32_mod268435456_certificate_remainder_first49000
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:11:49.564532+00:00
-- url     : https://prove2.me/submissions/894f280e-60ca-435d-9817-467cc258d4ff
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Logic.Function.Iterate
import Definitions.hex_df.hex_ed.Def_syracuseSevenMod32New21Step11Classes
import Definitions.hex_38.hex_a1.Def_syracuseSevenMod32New21Step12Classes
import Definitions.hex_6a.hex_c9.Def_syracuseSevenMod32New22Step11Classes
import Definitions.hex_e3.hex_f5.Def_syracuseSevenMod32New22Step12Classes
import Definitions.hex_d3.hex_04.Def_syracuseSevenMod32New22Step13Classes
import Definitions.hex_01.hex_bd.Def_syracuseSevenMod32New23Step11Chunk01Classes
import Definitions.hex_bb.hex_96.Def_syracuseSevenMod32New23Step12Chunk01Classes
import Definitions.hex_9c.hex_70.Def_syracuseSevenMod32New23Step13Chunk01Classes
import Definitions.hex_39.hex_85.Def_syracuseSevenMod32New23Step13Chunk02Classes
import Definitions.hex_83.hex_bf.Def_syracuseSevenMod32New24Step11Chunk01Classes
import Definitions.hex_17.hex_c0.Def_syracuseSevenMod32New24Step12Chunk01Classes
import Definitions.hex_30.hex_ad.Def_syracuseSevenMod32New24Step13Chunk01Classes
import Definitions.hex_70.hex_55.Def_syracuseSevenMod32New24Step13Chunk02Classes
import Definitions.hex_b1.hex_e9.Def_syracuseSevenMod32New24Step14Chunk01Classes
import Definitions.hex_50.hex_cd.Def_syracuseSevenMod32New24Step14Chunk02Classes
import Definitions.hex_83.hex_7c.Def_syracuseSevenMod32New24Step14Chunk03Classes
import Definitions.hex_e0.hex_60.Def_syracuseSevenMod32New24Step14Chunk04Classes
import Definitions.hex_85.hex_40.Def_syracuseSevenMod32New24Step14Chunk05Classes
import Definitions.hex_63.hex_c6.Def_syracuseSevenMod32New25Step11Chunk01Classes
import Definitions.hex_e6.hex_bb.Def_syracuseSevenMod32New25Step12Chunk01Classes
import Definitions.hex_48.hex_05.Def_syracuseSevenMod32New25Step13Chunk01Classes
import Definitions.hex_d1.hex_fd.Def_syracuseSevenMod32New25Step13Chunk02Classes
import Definitions.hex_7a.hex_fd.Def_syracuseSevenMod32New25Step14Chunk01Classes
import Definitions.hex_9e.hex_be.Def_syracuseSevenMod32New25Step14Chunk02Classes
import Definitions.hex_98.hex_95.Def_syracuseSevenMod32New25Step14Chunk03Classes
import Definitions.hex_19.hex_51.Def_syracuseSevenMod32New25Step14Chunk04Classes
import Definitions.hex_2e.hex_eb.Def_syracuseSevenMod32New25Step14Chunk05Classes
import Definitions.hex_18.hex_16.Def_syracuseSevenMod32New25Step15Chunk01Classes
import Definitions.hex_66.hex_6e.Def_syracuseSevenMod32New25Step15Chunk02Classes
import Definitions.hex_32.hex_a6.Def_syracuseSevenMod32New25Step15Chunk03Classes
import Definitions.hex_48.hex_f4.Def_syracuseSevenMod32New25Step15Chunk04Classes
import Definitions.hex_05.hex_65.Def_syracuseSevenMod32New25Step15Chunk05Classes
import Definitions.hex_a3.hex_8e.Def_syracuseSevenMod32New25Step15Chunk06Classes
import Definitions.hex_4e.hex_9a.Def_syracuseSevenMod32New25Step15Chunk07Classes
import Definitions.hex_cb.hex_26.Def_syracuseSevenMod32New25Step15Chunk08Classes
import Definitions.hex_ea.hex_34.Def_syracuseSevenMod32New25Step15Chunk09Classes
import Definitions.hex_09.hex_2a.Def_syracuseSevenMod32New25Step15Chunk10Classes
import Definitions.hex_e9.hex_89.Def_syracuseSevenMod32New25Step15Chunk11Classes
import Definitions.hex_70.hex_11.Def_syracuseSevenMod32New25Step15Chunk12Classes
import Definitions.hex_2b.hex_00.Def_syracuseSevenMod32New25Step15Chunk13Classes
import Definitions.hex_ee.hex_64.Def_syracuseSevenMod32New28Step14Small01Classes
import Definitions.hex_21.hex_0d.Def_syracuseSevenMod32New28Step14Small02Classes
import Definitions.hex_48.hex_b0.Def_syracuseSevenMod32New28Step14Small03Classes
import Definitions.hex_62.hex_d9.Def_syracuseSevenMod32New28Step14Small04Classes
import Definitions.hex_0b.hex_96.Def_syracuseSevenMod32New28Step14Small05Classes
import Definitions.hex_f8.hex_1b.Def_syracuseSevenMod32New28Step14Small06Classes
import Definitions.hex_4b.hex_1b.Def_syracuseSevenMod32New28Step14Small07Classes
import Definitions.hex_7a.hex_77.Def_syracuseSevenMod32New28Step14Small08Classes
import Definitions.hex_50.hex_d9.Def_syracuseSevenMod32New28Step14Wave2Chunk09Classes
import Definitions.hex_3a.hex_b8.Def_syracuseSevenMod32New28Step14Wave2Chunk10Classes
import Definitions.hex_24.hex_f7.Def_syracuseSevenMod32New28Step14Wave2Chunk11Classes
import Definitions.hex_63.hex_8a.Def_syracuseSevenMod32New28Step14Wave2Chunk12Classes
import Definitions.hex_d6.hex_b5.Def_syracuseSevenMod32New28Step14Wave2Chunk13Classes
import Definitions.hex_f4.hex_50.Def_syracuseSevenMod32New28Step14Wave2Chunk14Classes
import Definitions.hex_09.hex_2b.Def_syracuseSevenMod32New28Step14Wave2Chunk15Classes
import Definitions.hex_44.hex_8a.Def_syracuseSevenMod32New28Step14Wave2Chunk16Classes
import Definitions.hex_43.hex_8f.Def_syracuseSevenMod32New28Step14Wave2Chunk17Classes
import Definitions.hex_df.hex_d4.Def_syracuseSevenMod32New28Step14Wave2Chunk18Classes
import Definitions.hex_d8.hex_41.Def_syracuseSevenMod32New28Step14Wave2Chunk19Classes
import Definitions.hex_59.hex_80.Def_syracuseSevenMod32New28Step14Wave2Chunk20Classes
import Definitions.hex_4a.hex_78.Def_syracuseSevenMod32New28Step14Wave3Chunk21Classes
import Definitions.hex_cd.hex_e2.Def_syracuseSevenMod32New28Step14Wave3Chunk22Classes
import Definitions.hex_79.hex_b0.Def_syracuseSevenMod32New28Step14Wave3Chunk23Classes
import Definitions.hex_4c.hex_06.Def_syracuseSevenMod32New28Step14Wave3Chunk24Classes
import Definitions.hex_1b.hex_1e.Def_syracuseSevenMod32New28Step14Wave3Chunk25Classes
import Definitions.hex_a0.hex_56.Def_syracuseSevenMod32New28Step14Wave3Chunk26Classes
import Definitions.hex_7e.hex_06.Def_syracuseSevenMod32New28Step14Wave3Chunk27Classes
import Definitions.hex_24.hex_ae.Def_syracuseSevenMod32New28Step14Wave3Chunk28Classes
import Definitions.hex_40.hex_8c.Def_syracuseSevenMod32New28Step14Wave3Chunk29Classes
import Definitions.hex_64.hex_ec.Def_syracuseSevenMod32New28Step14Wave3Chunk30Classes
import Definitions.hex_08.hex_f0.Def_syracuseSevenMod32New28Step14Wave3Chunk31Classes
import Definitions.hex_bf.hex_5d.Def_syracuseSevenMod32New28Step14Wave3Chunk32Classes
import Definitions.hex_fa.hex_e3.Def_syracuseSevenMod32New28Step14Wave3Chunk33Classes
import Definitions.hex_01.hex_19.Def_syracuseSevenMod32New28Step14Wave3Chunk34Classes
import Definitions.hex_32.hex_fb.Def_syracuseSevenMod32New28Step14Wave3Chunk35Classes
import Definitions.hex_b7.hex_f4.Def_syracuseSevenMod32New28Step14Wave3Chunk36Classes
import Definitions.hex_e2.hex_25.Def_syracuseSevenMod32New28Step14Wave3Chunk37Classes
import Definitions.hex_9d.hex_fa.Def_syracuseSevenMod32New28Step14Wave3Chunk38Classes
import Definitions.hex_f4.hex_db.Def_syracuseSevenMod32New28Step14Wave3Chunk39Classes
import Definitions.hex_12.hex_e3.Def_syracuseSevenMod32New28Step14Wave3Chunk40Classes
import Definitions.hex_32.hex_8e.Def_syracuseSevenMod32New28Step14Wave4Chunk41Classes
import Definitions.hex_61.hex_ab.Def_syracuseSevenMod32New28Step14Wave4Chunk42Classes
import Definitions.hex_31.hex_4d.Def_syracuseSevenMod32New28Step14Wave4Chunk43Classes
import Definitions.hex_c6.hex_a3.Def_syracuseSevenMod32New28Step14Wave4Chunk44Classes
import Definitions.hex_23.hex_40.Def_syracuseSevenMod32New28Step14Wave4Chunk45Classes
import Definitions.hex_77.hex_82.Def_syracuseSevenMod32New28Step14Wave4Chunk46Classes
import Definitions.hex_6a.hex_8f.Def_syracuseSevenMod32New28Step14Wave4Chunk47Classes
import Definitions.hex_a5.hex_0a.Def_syracuseSevenMod32New28Step14Wave4Chunk48Classes
import Definitions.hex_c1.hex_78.Def_syracuseSevenMod32New28Step14Wave4Chunk49Classes
import Definitions.hex_52.hex_c8.Def_syracuseSevenMod32New28Step14Wave4Chunk50Classes
import Definitions.hex_60.hex_00.Def_syracuseSevenMod32New28Step14Wave4Chunk51Classes
import Definitions.hex_3b.hex_9e.Def_syracuseSevenMod32New28Step14Wave4Chunk52Classes
import Definitions.hex_11.hex_d9.Def_syracuseSevenMod32New28Step14Wave4Chunk53Classes
import Definitions.hex_fb.hex_f9.Def_syracuseSevenMod32New28Step14Wave4Chunk54Classes
import Definitions.hex_67.hex_92.Def_syracuseSevenMod32New28Step14Wave4Chunk55Classes
import Definitions.hex_d6.hex_9f.Def_syracuseSevenMod32New28Step14Wave4Chunk56Classes
import Definitions.hex_9e.hex_13.Def_syracuseSevenMod32New28Step14Wave4Chunk57Classes
import Definitions.hex_21.hex_e8.Def_syracuseSevenMod32New28Step14Wave4Chunk58Classes
import Definitions.hex_f1.hex_e0.Def_syracuseSevenMod32New28Step14Wave4Chunk59Classes
import Definitions.hex_29.hex_04.Def_syracuseSevenMod32New28Step14Wave4Chunk60Classes
import Definitions.hex_62.hex_ec.Def_syracuseSevenMod32New28Step14Wave5Chunk61Classes
import Definitions.hex_f0.hex_9e.Def_syracuseSevenMod32New28Step14Wave5Chunk62Classes
import Definitions.hex_3c.hex_11.Def_syracuseSevenMod32New28Step14Wave5Chunk63Classes
import Definitions.hex_51.hex_a1.Def_syracuseSevenMod32New28Step14Wave5Chunk64Classes
import Definitions.hex_31.hex_5e.Def_syracuseSevenMod32New28Step14Wave5Chunk65Classes
import Definitions.hex_98.hex_21.Def_syracuseSevenMod32New28Step14Wave5Chunk66Classes
import Definitions.hex_94.hex_66.Def_syracuseSevenMod32New28Step14Wave5Chunk67Classes
import Definitions.hex_6d.hex_a8.Def_syracuseSevenMod32New28Step14Wave5Chunk68Classes
import Definitions.hex_bd.hex_a5.Def_syracuseSevenMod32New28Step14Wave5Chunk69Classes
import Definitions.hex_46.hex_a0.Def_syracuseSevenMod32New28Step14Wave5Chunk70Classes
import Definitions.hex_8c.hex_1d.Def_syracuseSevenMod32New28Step14Wave5Chunk71Classes
import Definitions.hex_4e.hex_a8.Def_syracuseSevenMod32New28Step14Wave5Chunk72Classes
import Definitions.hex_c4.hex_8a.Def_syracuseSevenMod32New28Step14Wave5Chunk73Classes
import Definitions.hex_ad.hex_71.Def_syracuseSevenMod32New28Step14Wave5Chunk74Classes
import Definitions.hex_15.hex_e0.Def_syracuseSevenMod32New28Step14Wave5Chunk75Classes
import Definitions.hex_a0.hex_5a.Def_syracuseSevenMod32New28Step14Wave5Chunk76Classes
import Definitions.hex_c3.hex_5d.Def_syracuseSevenMod32New28Step14Wave5Chunk77Classes
import Definitions.hex_ab.hex_b2.Def_syracuseSevenMod32New28Step14Wave5Chunk78Classes
import Definitions.hex_a8.hex_36.Def_syracuseSevenMod32New28Step14Wave5Chunk79Classes
import Definitions.hex_8c.hex_3e.Def_syracuseSevenMod32New28Step14Wave5Chunk80Classes
import Definitions.hex_e3.hex_b7.Def_syracuseSevenMod32New28Step14Wave6Chunk81Classes
import Definitions.hex_4c.hex_0c.Def_syracuseSevenMod32New28Step14Wave6Chunk82Classes
import Definitions.hex_08.hex_ab.Def_syracuseSevenMod32New28Step14Wave6Chunk83Classes
import Definitions.hex_22.hex_a7.Def_syracuseSevenMod32New28Step14Wave6Chunk84Classes
import Definitions.hex_1a.hex_bb.Def_syracuseSevenMod32New28Step14Wave6Chunk85Classes
import Definitions.hex_09.hex_61.Def_syracuseSevenMod32New28Step14Wave6Chunk86Classes
import Definitions.hex_b4.hex_03.Def_syracuseSevenMod32New28Step14Wave6Chunk87Classes
import Definitions.hex_18.hex_20.Def_syracuseSevenMod32New28Step14Wave6Chunk88Classes
import Definitions.hex_49.hex_c8.Def_syracuseSevenMod32New28Step14Wave6Chunk89Classes
import Definitions.hex_a4.hex_6f.Def_syracuseSevenMod32New28Step14Wave6Chunk90Classes
import Definitions.hex_d9.hex_39.Def_syracuseSevenMod32New28Step14Wave6Chunk91Classes
import Definitions.hex_8f.hex_e6.Def_syracuseSevenMod32New28Step14Wave6Chunk92Classes
import Definitions.hex_d3.hex_28.Def_syracuseSevenMod32New28Step14Wave6Chunk93Classes
import Definitions.hex_b4.hex_51.Def_syracuseSevenMod32New28Step14Wave6Chunk94Classes
import Definitions.hex_b2.hex_34.Def_syracuseSevenMod32New28Step14Wave6Chunk95Classes
import Definitions.hex_55.hex_2a.Def_syracuseSevenMod32New28Step14Wave6Chunk96Classes
import Definitions.hex_c3.hex_fb.Def_syracuseSevenMod32New28Step14Wave6Chunk97Classes
import Definitions.hex_37.hex_0f.Def_syracuseSevenMod32New28Step14Wave6Chunk98Classes
import Definitions.hex_b6.hex_d1.Def_syracuseSevenMod32New28Step14Wave6Chunk99Classes
import Definitions.hex_db.hex_2f.Def_syracuseSevenMod32New28Step14Wave6Chunk100Classes
import Definitions.hex_74.hex_45.Def_syracuseSevenMod32New28Step14Wave7Chunk101Classes
import Definitions.hex_fc.hex_fd.Def_syracuseSevenMod32New28Step14Wave7Chunk102Classes
import Definitions.hex_52.hex_43.Def_syracuseSevenMod32New28Step14Wave7Chunk103Classes
import Definitions.hex_9c.hex_66.Def_syracuseSevenMod32New28Step14Wave7Chunk104Classes
import Definitions.hex_58.hex_5a.Def_syracuseSevenMod32New28Step14Wave7Chunk105Classes
import Definitions.hex_8a.hex_19.Def_syracuseSevenMod32New28Step14Wave7Chunk106Classes
import Definitions.hex_7b.hex_85.Def_syracuseSevenMod32New28Step14Wave7Chunk107Classes
import Definitions.hex_0b.hex_67.Def_syracuseSevenMod32New28Step14Wave7Chunk108Classes
import Definitions.hex_04.hex_f9.Def_syracuseSevenMod32New28Step14Wave7Chunk109Classes
import Definitions.hex_01.hex_dd.Def_syracuseSevenMod32New28Step14Wave7Chunk110Classes
import Definitions.hex_81.hex_ce.Def_syracuseSevenMod32New28Step14Wave7Chunk111Classes
import Definitions.hex_af.hex_a7.Def_syracuseSevenMod32New28Step14Wave7Chunk112Classes
import Definitions.hex_ea.hex_eb.Def_syracuseSevenMod32New28Step14Wave7Chunk113Classes
import Definitions.hex_20.hex_e6.Def_syracuseSevenMod32New28Step14Wave7Chunk114Classes
import Definitions.hex_61.hex_f7.Def_syracuseSevenMod32New28Step14Wave7Chunk115Classes
import Definitions.hex_8a.hex_04.Def_syracuseSevenMod32New28Step14Wave7Chunk116Classes
import Definitions.hex_bc.hex_ab.Def_syracuseSevenMod32New28Step14Wave7Chunk117Classes
import Definitions.hex_bc.hex_e2.Def_syracuseSevenMod32New28Step14Wave7Chunk118Classes
import Definitions.hex_a0.hex_48.Def_syracuseSevenMod32New28Step14Wave7Chunk119Classes
import Definitions.hex_81.hex_e8.Def_syracuseSevenMod32New28Step14Wave7Chunk120Classes
import Definitions.hex_19.hex_c6.Def_syracuseSevenMod32New28Step14Wave8Chunk121Classes
import Definitions.hex_1d.hex_ba.Def_syracuseSevenMod32New28Step14Wave8Chunk122Classes
import Definitions.hex_61.hex_05.Def_syracuseSevenMod32New28Step14Wave8Chunk123Classes
import Definitions.hex_51.hex_ed.Def_syracuseSevenMod32New28Step14Wave8Chunk124Classes
import Definitions.hex_f8.hex_5b.Def_syracuseSevenMod32New28Step14Wave8Chunk125Classes
import Definitions.hex_a2.hex_33.Def_syracuseSevenMod32New28Step14Wave8Chunk126Classes
import Definitions.hex_48.hex_33.Def_syracuseSevenMod32New28Step14Wave8Chunk127Classes
import Definitions.hex_d5.hex_90.Def_syracuseSevenMod32New28Step14Wave8Chunk128Classes
import Definitions.hex_2f.hex_d3.Def_syracuseSevenMod32New28Step14Wave8Chunk129Classes
import Definitions.hex_6d.hex_4b.Def_syracuseSevenMod32New28Step14Wave8Chunk130Classes
import Definitions.hex_4b.hex_58.Def_syracuseSevenMod32New28Step14Wave8Chunk131Classes
import Definitions.hex_52.hex_90.Def_syracuseSevenMod32New28Step14Wave8Chunk132Classes
import Definitions.hex_0d.hex_ad.Def_syracuseSevenMod32New28Step14Wave8Chunk133Classes
import Definitions.hex_88.hex_ef.Def_syracuseSevenMod32New28Step14Wave8Chunk134Classes
import Definitions.hex_55.hex_e0.Def_syracuseSevenMod32New28Step14Wave8Chunk135Classes
import Definitions.hex_04.hex_e1.Def_syracuseSevenMod32New28Step14Wave8Chunk136Classes
import Definitions.hex_2c.hex_2c.Def_syracuseSevenMod32New28Step14Wave8Chunk137Classes
import Definitions.hex_4d.hex_5d.Def_syracuseSevenMod32New28Step14Wave8Chunk138Classes
import Definitions.hex_3f.hex_cd.Def_syracuseSevenMod32New28Step14Wave8Chunk139Classes
import Definitions.hex_ea.hex_28.Def_syracuseSevenMod32New28Step14Wave8Chunk140Classes
import Definitions.hex_96.hex_d9.Def_syracuseSevenMod32New28Step14Wave9Chunk141Classes
import Definitions.hex_a0.hex_d8.Def_syracuseSevenMod32New28Step14Wave9Chunk142Classes
import Definitions.hex_f6.hex_e0.Def_syracuseSevenMod32New28Step14Wave9Chunk143Classes
import Definitions.hex_54.hex_ff.Def_syracuseSevenMod32New28Step14Wave9Chunk144Classes
import Definitions.hex_10.hex_95.Def_syracuseSevenMod32New28Step14Wave9Chunk145Classes
import Definitions.hex_85.hex_31.Def_syracuseSevenMod32New28Step14Wave9Chunk146Classes
import Definitions.hex_f5.hex_69.Def_syracuseSevenMod32New28Step14Wave9Chunk147Classes
import Definitions.hex_a3.hex_05.Def_syracuseSevenMod32New28Step14Wave9Chunk148Classes
import Definitions.hex_25.hex_b1.Def_syracuseSevenMod32New28Step14Wave9Chunk149Classes
import Definitions.hex_c1.hex_c1.Def_syracuseSevenMod32New28Step14Wave9Chunk150Classes
import Definitions.hex_cb.hex_78.Def_syracuseSevenMod32New28Step14Wave9Chunk151Classes
import Definitions.hex_5a.hex_2b.Def_syracuseSevenMod32New28Step14Wave9Chunk152Classes
import Definitions.hex_8e.hex_d8.Def_syracuseSevenMod32New28Step14Wave9Chunk153Classes
import Definitions.hex_cb.hex_d9.Def_syracuseSevenMod32New28Step14Wave9Chunk154Classes
import Definitions.hex_ad.hex_dd.Def_syracuseSevenMod32New28Step14Wave9Chunk155Classes
import Definitions.hex_15.hex_1f.Def_syracuseSevenMod32New28Step14Wave9Chunk156Classes
import Definitions.hex_45.hex_df.Def_syracuseSevenMod32New28Step14Wave9Chunk157Classes
import Definitions.hex_c6.hex_4f.Def_syracuseSevenMod32New28Step14Wave9Chunk158Classes
import Definitions.hex_19.hex_11.Def_syracuseSevenMod32New28Step14Wave9Chunk159Classes
import Definitions.hex_2a.hex_69.Def_syracuseSevenMod32New28Step14Wave9Chunk160Classes
import Theorems.hex_81.hex_17.Thm_syracuse_descent_residual_seven_mod32_mod268435456_certificate_remainder_first55968
import Theorems.hex_ee.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk141
import Theorems.hex_00.hex_c7.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk142
import Theorems.hex_16.hex_2b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk143
import Theorems.hex_d4.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk144
import Theorems.hex_4a.hex_cb.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk145
import Theorems.hex_91.hex_b4.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk146
import Theorems.hex_27.hex_94.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk147
import Theorems.hex_76.hex_7c.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk148
import Theorems.hex_05.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk149
import Theorems.hex_9e.hex_b8.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk150
import Theorems.hex_f2.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk151
import Theorems.hex_e2.hex_f2.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk152
import Theorems.hex_f9.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk153
import Theorems.hex_9a.hex_c0.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk154
import Theorems.hex_11.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk155
import Theorems.hex_7c.hex_a8.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk156
import Theorems.hex_3b.hex_6b.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk157
import Theorems.hex_92.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk158
import Theorems.hex_40.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk159
import Theorems.hex_e7.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave9_chunk160
set_option autoImplicit false
set_option maxRecDepth 200000


theorem solution (n : ℕ)
    (h : n % 128 = 39 ∨ n % 128 = 71 ∨ n % 128 = 103)
    (h256 : n % 256 ≠ 39 ∧ n % 256 ≠ 199)
    (h1024 : n % 1024 ≠ 423 ∧ n % 1024 ≠ 583 ∧ n % 1024 ≠ 999)
    (h4096 : n % 4096 ≠ 231 ∧ n % 4096 ≠ 615 ∧ n % 4096 ≠ 935 ∧ n % 4096 ≠ 1703 ∧ n % 4096 ≠ 3143 ∧ n % 4096 ≠ 3559 ∧ n % 4096 ≠ 3911)
    (h8192 : n % 8192 ∉ ({679, 1191, 2663, 3687, 4199, 4455, 5191, 5607, 5959, 6215,
      6375, 6631, 6983, 7079, 7399, 7495, 7847, 7911, 8103} : Finset ℕ))
    (h32768 : n % 32768 ∉ ({839, 1095, 2119, 2279, 2727, 2983, 3303, 4007, 6503, 6759,
      7783, 9959, 10055, 11079, 11943, 12967, 14439, 16743, 16871, 17735,
      17767, 19623, 20199, 21223, 23399, 24647, 24679, 25703, 25831, 26087,
      26535, 27111, 27975, 28999, 29863, 30311, 30887} : Finset ℕ))
    (h65536 : n % 65536 ∉ ({359, 1351, 2407, 2791, 2887, 3239, 3815, 4775, 5863, 6247,
      7015, 8263, 8551, 9319, 9543, 10151, 10727, 11431, 12007, 12615,
      12775, 13671, 13927, 14503, 15207, 16455, 17127, 17223, 17479, 17511,
      18343, 18919, 19111, 19367, 19687, 20807, 21735, 22119, 22695, 22887,
      23143, 25415, 25671, 26343, 26439, 27303, 27559, 27879, 28327, 31079,
      31335, 33255, 34151, 34535, 34631, 36519, 37607, 37735, 40039, 41063,
      41447, 42215, 42343, 42471, 43111, 43335, 44359, 45223, 45799, 46247,
      46407, 48295, 49255, 50407, 50663, 51271, 51431, 52071, 52551, 53159,
      53319, 54375, 54439, 55207, 56935, 57671, 58983, 59463, 59559, 59623,
      60231, 61351, 62119, 62279, 63335, 63591, 64167, 64871, 65127} : Finset ℕ))
    (h524288 : n % 524288 ∉ ({
          6055, 12199, 13031, 17639, 20391, 20551, 24423, 25447, 26695, 26855, 27495, 30055, 30567,
          31591, 32103, 35175, 39783, 41319, 55463, 59719, 60071, 62791, 68935, 69287, 74215,
          77127, 80999, 83431, 84071, 87143, 88167, 91751, 96359, 97895, 109287, 112359, 115431,
          116455, 116647, 120039, 124647, 125863, 126183, 133991, 136039, 140647, 151719, 154791,
          157863, 158887, 162119, 162471, 164167, 167079, 168263, 168615, 168775, 172871, 173383,
          176455, 176615, 181063, 182087, 182759, 187495, 190279, 190567, 196711, 204903, 215783,
          218855, 219047, 224999, 225191, 225351, 229447, 233191, 235367, 236903, 237639, 238663,
          239975, 243047, 244071, 244583, 246855, 252263, 258215, 261287, 267431, 270663, 272711,
          275271, 275623, 275783, 281415, 281927, 289607, 289895, 291943, 296039, 296551, 300647,
          301159, 304231, 308839, 309863, 318055, 318183, 320231, 324327, 324839, 328935, 329447,
          331847, 332519, 337127, 337991, 338151, 340839, 341863, 343399, 346183, 346343, 346471,
          346983, 352615, 360615, 360807, 362663, 366759, 367271, 371367, 371879, 374951, 379559,
          380583, 381255, 381415, 385511, 385863, 388775, 393703, 394727, 395079, 398439, 400487,
          402919, 403047, 403559, 409191, 409703, 417383, 423847, 426727, 427943, 428775, 431335,
          431847, 436135, 437159, 437479, 437991, 442439, 444263, 445351, 445671, 445799, 447335,
          447847, 451655, 451943, 457063, 460135, 469159, 471207, 473767, 474279, 477511, 479911,
          480423, 480583, 483655, 484679, 487911, 488103, 488263, 492871, 494055, 494407, 502247,
          509031, 513639, 522855
        } : Finset ℕ))
    (h1048576 : n % 1048576 ∉ ({
          5287, 8519, 10567, 13479, 13639, 19783, 27751, 29799, 33895, 39015, 42087, 56039, 58087,
          62183, 67303, 70375, 81255, 84327, 90471, 98663, 105127, 109223, 117415, 118439, 123719,
          126631, 132935, 140903, 147047, 155239, 161703, 165799, 169191, 173991, 175015, 175335,
          180295, 182119, 183207, 183527, 185191, 189511, 207015, 209063, 212135, 215367, 218279,
          218439, 221511, 222535, 225767, 230727, 231911, 240103, 246887, 275175, 292199, 294247,
          297319, 303463, 322215, 331431, 353895, 360039, 378791, 382183, 388007, 388327, 396135,
          398183, 413863, 416935, 420007, 421031, 424263, 426311, 429223, 430407, 435527, 438599,
          438759, 444903, 449639, 452711, 458855, 467047, 477927, 480999, 487143, 495335, 499047,
          502119, 505191, 506215, 514407, 537415, 543559, 551751, 558695, 562791, 570983, 572007,
          580199, 586983, 591079, 593991, 599271, 600135, 600295, 602983, 604007, 608327, 608487,
          609127, 622759, 624807, 628903, 634023, 637095, 643399, 643559, 647655, 655847, 656871,
          660583, 662631, 665063, 665703, 671847, 688871, 690919, 693991, 700135, 707943, 709991,
          714087, 719207, 722279, 735911, 742055, 750247, 750407, 756551, 775783, 784999, 792487,
          798631, 804071, 806823, 806983, 810855, 811879, 813127, 813287, 813927, 816999, 818023,
          826215, 841895, 846151, 849223, 855367, 860647, 863559, 867431, 869863, 870503, 873575,
          874599, 882791, 895719, 898791, 901863, 902887, 911079, 927079, 948903, 955047, 955207,
          959303, 967495, 968519, 976711, 1005479, 1011623, 1011783, 1015879, 1021799, 1024071,
          1025095, 1031015, 1033287, 1044647, 1047719
        } : Finset ℕ))
    (h21_11 : n % 2097152 ∉ syracuseSevenMod32New21Step11Classes)
    (h21_12 : n % 2097152 ∉ syracuseSevenMod32New21Step12Classes)
    (h22_11 : n % 4194304 ∉ syracuseSevenMod32New22Step11Classes)
    (h22_12 : n % 4194304 ∉ syracuseSevenMod32New22Step12Classes)
    (h22_13 : n % 4194304 ∉ syracuseSevenMod32New22Step13Classes)
    (h23_11_01 : n % 8388608 ∉ syracuseSevenMod32New23Step11Chunk01Classes)
    (h23_12_01 : n % 8388608 ∉ syracuseSevenMod32New23Step12Chunk01Classes)
    (h23_13_01 : n % 8388608 ∉ syracuseSevenMod32New23Step13Chunk01Classes)
    (h23_13_02 : n % 8388608 ∉ syracuseSevenMod32New23Step13Chunk02Classes)
    (h24_11_01 : n % 16777216 ∉ syracuseSevenMod32New24Step11Chunk01Classes)
    (h24_12_01 : n % 16777216 ∉ syracuseSevenMod32New24Step12Chunk01Classes)
    (h24_13_01 : n % 16777216 ∉ syracuseSevenMod32New24Step13Chunk01Classes)
    (h24_13_02 : n % 16777216 ∉ syracuseSevenMod32New24Step13Chunk02Classes)
    (h24_14_01 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk01Classes)
    (h24_14_02 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk02Classes)
    (h24_14_03 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk03Classes)
    (h24_14_04 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk04Classes)
    (h24_14_05 : n % 16777216 ∉ syracuseSevenMod32New24Step14Chunk05Classes)
    (h25_11_01 : n % 33554432 ∉ syracuseSevenMod32New25Step11Chunk01Classes)
    (h25_12_01 : n % 33554432 ∉ syracuseSevenMod32New25Step12Chunk01Classes)
    (h25_13_01 : n % 33554432 ∉ syracuseSevenMod32New25Step13Chunk01Classes)
    (h25_13_02 : n % 33554432 ∉ syracuseSevenMod32New25Step13Chunk02Classes)
    (h25_14_01 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk01Classes)
    (h25_14_02 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk02Classes)
    (h25_14_03 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk03Classes)
    (h25_14_04 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk04Classes)
    (h25_14_05 : n % 33554432 ∉ syracuseSevenMod32New25Step14Chunk05Classes)
    (h25_15_01 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk01Classes)
    (h25_15_02 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk02Classes)
    (h25_15_03 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk03Classes)
    (h25_15_04 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk04Classes)
    (h25_15_05 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk05Classes)
    (h25_15_06 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk06Classes)
    (h25_15_07 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk07Classes)
    (h25_15_08 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk08Classes)
    (h25_15_09 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk09Classes)
    (h25_15_10 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk10Classes)
    (h25_15_11 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk11Classes)
    (h25_15_12 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk12Classes)
    (h25_15_13 : n % 33554432 ∉ syracuseSevenMod32New25Step15Chunk13Classes)
    (hlarge : 2310000 ≤ n)
    (hnew : n % 67108864 ∉ ([1895, 2535, 4967, 9031, 12455, 15079, 16711, 18535, 22375, 35143, 36583, 45895, 46311, 49319, 55015, 59239, 60327, 61511, 76103, 89447, 95559, 111975, 113767, 129767] : List ℕ))
    (hadditional : n % 67108864 ∉ ([130215, 133223, 137063, 137895, 140359, 144199, 156135, 176999, 186983, 195431, 200359, 206183, 207591, 210855, 213095, 213863, 216743, 225447, 230503, 233319, 233959, 243303, 248135, 254439] : List ℕ))
    (hmore : n % 67108864 ∉ ([256679, 257703, 267591, 270439, 273063, 273255, 280167, 280807, 284007, 288071, 296167, 302247, 306279, 312167, 313191, 313831, 314023, 316231, 329575, 332647, 337511, 339303, 342759, 345831, 348071, 350055, 359591, 363623, 363687, 365671, 370759, 371175, 376423, 380263, 383303, 383335, 387175, 400103, 404807, 414535, 423239, 425831, 427495, 437415, 439655, 440039, 443495, 444327] : List ℕ))
    (hnext : n % 67108864 ∉ ([456039, 459495, 460903, 465575, 468455, 470247, 496807, 497991, 501671, 514663, 524359, 538535, 539751, 542567, 557799, 560999, 575815, 576615, 581479, 599911, 602183, 610471, 616551, 620391, 622663, 623847, 641511, 649031, 651431, 664391, 664807, 673895, 674919, 679783, 682055, 687271, 688295, 697191, 710823, 710983, 714055, 717287, 722151, 725159, 739399, 745639, 746855, 751527] : List ℕ))
    (hs1 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small01Classes)
    (hs2 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small02Classes)
    (hs3 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small03Classes)
    (hs4 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small04Classes)
    (hs5 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small05Classes)
    (hs6 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small06Classes)
    (hs7 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small07Classes)
    (hs8 : n % 268435456 ∉ syracuseSevenMod32New28Step14Small08Classes)
    (hw9 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk09Classes)
    (hw10 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk10Classes)
    (hw11 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk11Classes)
    (hw12 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk12Classes)
    (hw13 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk13Classes)
    (hw14 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk14Classes)
    (hw15 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk15Classes)
    (hw16 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk16Classes)
    (hw17 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk17Classes)
    (hw18 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk18Classes)
    (hw19 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk19Classes)
    (hw20 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave2Chunk20Classes)
    (hw21 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk21Classes)
    (hw22 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk22Classes)
    (hw23 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk23Classes)
    (hw24 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk24Classes)
    (hw25 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk25Classes)
    (hw26 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk26Classes)
    (hw27 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk27Classes)
    (hw28 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk28Classes)
    (hw29 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk29Classes)
    (hw30 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk30Classes)
    (hw31 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk31Classes)
    (hw32 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk32Classes)
    (hw33 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk33Classes)
    (hw34 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk34Classes)
    (hw35 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk35Classes)
    (hw36 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk36Classes)
    (hw37 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk37Classes)
    (hw38 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk38Classes)
    (hw39 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk39Classes)
    (hw40 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave3Chunk40Classes)
    (hw41 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk41Classes)
    (hw42 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk42Classes)
    (hw43 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk43Classes)
    (hw44 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk44Classes)
    (hw45 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk45Classes)
    (hw46 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk46Classes)
    (hw47 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk47Classes)
    (hw48 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk48Classes)
    (hw49 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk49Classes)
    (hw50 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk50Classes)
    (hw51 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk51Classes)
    (hw52 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk52Classes)
    (hw53 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk53Classes)
    (hw54 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk54Classes)
    (hw55 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk55Classes)
    (hw56 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk56Classes)
    (hw57 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk57Classes)
    (hw58 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk58Classes)
    (hw59 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk59Classes)
    (hw60 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave4Chunk60Classes)
    (hw61 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk61Classes)
    (hw62 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk62Classes)
    (hw63 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk63Classes)
    (hw64 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk64Classes)
    (hw65 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk65Classes)
    (hw66 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk66Classes)
    (hw67 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk67Classes)
    (hw68 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk68Classes)
    (hw69 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk69Classes)
    (hw70 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk70Classes)
    (hw71 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk71Classes)
    (hw72 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk72Classes)
    (hw73 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk73Classes)
    (hw74 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk74Classes)
    (hw75 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk75Classes)
    (hw76 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk76Classes)
    (hw77 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk77Classes)
    (hw78 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk78Classes)
    (hw79 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk79Classes)
    (hw80 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave5Chunk80Classes)
    (hw81 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk81Classes)
    (hw82 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk82Classes)
    (hw83 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk83Classes)
    (hw84 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk84Classes)
    (hw85 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk85Classes)
    (hw86 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk86Classes)
    (hw87 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk87Classes)
    (hw88 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk88Classes)
    (hw89 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk89Classes)
    (hw90 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk90Classes)
    (hw91 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk91Classes)
    (hw92 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk92Classes)
    (hw93 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk93Classes)
    (hw94 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk94Classes)
    (hw95 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk95Classes)
    (hw96 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk96Classes)
    (hw97 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk97Classes)
    (hw98 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk98Classes)
    (hw99 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk99Classes)
    (hw100 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave6Chunk100Classes)
    (hw101 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk101Classes)
    (hw102 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk102Classes)
    (hw103 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk103Classes)
    (hw104 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk104Classes)
    (hw105 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk105Classes)
    (hw106 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk106Classes)
    (hw107 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk107Classes)
    (hw108 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk108Classes)
    (hw109 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk109Classes)
    (hw110 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk110Classes)
    (hw111 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk111Classes)
    (hw112 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk112Classes)
    (hw113 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk113Classes)
    (hw114 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk114Classes)
    (hw115 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk115Classes)
    (hw116 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk116Classes)
    (hw117 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk117Classes)
    (hw118 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk118Classes)
    (hw119 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk119Classes)
    (hw120 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave7Chunk120Classes)
    (hw121 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk121Classes)
    (hw122 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk122Classes)
    (hw123 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk123Classes)
    (hw124 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk124Classes)
    (hw125 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk125Classes)
    (hw126 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk126Classes)
    (hw127 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk127Classes)
    (hw128 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk128Classes)
    (hw129 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk129Classes)
    (hw130 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk130Classes)
    (hw131 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk131Classes)
    (hw132 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk132Classes)
    (hw133 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk133Classes)
    (hw134 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk134Classes)
    (hw135 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk135Classes)
    (hw136 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk136Classes)
    (hw137 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk137Classes)
    (hw138 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk138Classes)
    (hw139 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk139Classes)
    (hw140 : n % 268435456 ∉ syracuseSevenMod32New28Step14Wave8Chunk140Classes) :
    ∃ t : ℕ, syracuseStep^[t] n < n := by
  by_cases hw141 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk141Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk141 n hw141⟩
  by_cases hw142 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk142Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk142 n hw142⟩
  by_cases hw143 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk143Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk143 n hw143⟩
  by_cases hw144 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk144Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk144 n hw144⟩
  by_cases hw145 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk145Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk145 n hw145⟩
  by_cases hw146 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk146Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk146 n hw146⟩
  by_cases hw147 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk147Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk147 n hw147⟩
  by_cases hw148 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk148Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk148 n hw148⟩
  by_cases hw149 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk149Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk149 n hw149⟩
  by_cases hw150 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk150Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk150 n hw150⟩
  by_cases hw151 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk151Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk151 n hw151⟩
  by_cases hw152 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk152Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk152 n hw152⟩
  by_cases hw153 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk153Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk153 n hw153⟩
  by_cases hw154 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk154Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk154 n hw154⟩
  by_cases hw155 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk155Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk155 n hw155⟩
  by_cases hw156 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk156Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk156 n hw156⟩
  by_cases hw157 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk157Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk157 n hw157⟩
  by_cases hw158 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk158Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk158 n hw158⟩
  by_cases hw159 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk159Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk159 n hw159⟩
  by_cases hw160 : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave9Chunk160Classes
  · exact ⟨15, syracuse_descent_seven_mod32_mod268435456_wave9_chunk160 n hw160⟩
  · exact syracuse_descent_residual_seven_mod32_mod268435456_certificate_remainder_first55968 n h h256 h1024 h4096 h8192 h32768 h65536 h524288 h1048576 h21_11 h21_12 h22_11 h22_12 h22_13 h23_11_01 h23_12_01 h23_13_01 h23_13_02 h24_11_01 h24_12_01 h24_13_01 h24_13_02 h24_14_01 h24_14_02 h24_14_03 h24_14_04 h24_14_05 h25_11_01 h25_12_01 h25_13_01 h25_13_02 h25_14_01 h25_14_02 h25_14_03 h25_14_04 h25_14_05 h25_15_01 h25_15_02 h25_15_03 h25_15_04 h25_15_05 h25_15_06 h25_15_07 h25_15_08 h25_15_09 h25_15_10 h25_15_11 h25_15_12 h25_15_13 hlarge hnew hadditional hmore hnext hs1 hs2 hs3 hs4 hs5 hs6 hs7 hs8 hw9 hw10 hw11 hw12 hw13 hw14 hw15 hw16 hw17 hw18 hw19 hw20 hw21 hw22 hw23 hw24 hw25 hw26 hw27 hw28 hw29 hw30 hw31 hw32 hw33 hw34 hw35 hw36 hw37 hw38 hw39 hw40 hw41 hw42 hw43 hw44 hw45 hw46 hw47 hw48 hw49 hw50 hw51 hw52 hw53 hw54 hw55 hw56 hw57 hw58 hw59 hw60 hw61 hw62 hw63 hw64 hw65 hw66 hw67 hw68 hw69 hw70 hw71 hw72 hw73 hw74 hw75 hw76 hw77 hw78 hw79 hw80 hw81 hw82 hw83 hw84 hw85 hw86 hw87 hw88 hw89 hw90 hw91 hw92 hw93 hw94 hw95 hw96 hw97 hw98 hw99 hw100 hw101 hw102 hw103 hw104 hw105 hw106 hw107 hw108 hw109 hw110 hw111 hw112 hw113 hw114 hw115 hw116 hw117 hw118 hw119 hw120 hw121 hw122 hw123 hw124 hw125 hw126 hw127 hw128 hw129 hw130 hw131 hw132 hw133 hw134 hw135 hw136 hw137 hw138 hw139 hw140 hw141 hw142 hw143 hw144 hw145 hw146 hw147 hw148 hw149 hw150 hw151 hw152 hw153 hw154 hw155 hw156 hw157 hw158 hw159 hw160

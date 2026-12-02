-- Prove2me | solution 1 for sudoku16_xor_84_weight_case_59_physical_sources_16384_18431
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T13:59:13.24128+00:00
-- url     : https://prove2.me/submissions/4fdf7142-620a-4d3d-ad91-1b8fa96e8bea

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private def route16384Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x311140902921409015414090294140903c014090003e409000d640900456409 else 0xc2540901505409011194090301940902069409009294090055140901451409) else (if k<3 then 0x88b40901113409001c3409002c340900343409003834090045540901055409 else 0x2888c0903208c0900cc0c0901640c0902980c0903c00c090001f4090003b409)) else (if k<6 then (if k<5 then 0x30cc090220cc09008c4c0900644c0900c44c0903104c09004c8c0900c88c09 else 0x1c2c09002c2c0900342c0902c02c0903802c09000ccc090084cc090048cc09) else (if k<7 then 0x1ec090002ec0900036c090003ac090088ac0901112c0900862c0902222c09 else 0x491c0902221c09001c1c09002c1c0900381c0902c01c0903401c0903801c09))) else (if k<12 then (if k<10 then (if k<9 then 0x303c0902103c0902403c0903003c090002dc0900035c0900039c0900889c09 else 0x113c0900413c0901013c0900223c0900143c0900843c0900483c0900883c09) else (if k<11 then 0x47c0900207c090001bc090002bc090080bc090200bc0900033c0900093c09 else 0x101948203011482004550820144508201045882002458820105508200017c09)) else (if k<14 then (if k<13 then 0x22c840100cc840101d0840103c084010266040103d0040100221c8202201c82 else 0x164440101c44401038444010078440103304401004784010249840100968401) else (if k<15 then 0x130c4010320c40102134401011544010226440102624401006c440101544401 else 0x21924010066240102622401003c240103c024010013c4010212c40100c8c401))))
def route16384 (i : Nat) := (route16384Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit16384 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (16384+x)) (route16384 x)
private theorem certificate16384 : (List.range 128).all audit16384=true := by decide +kernel
private theorem block16384 (j : Nat) (low : 16384≤j) (high : j<16512) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-16384<128 := by omega
  have same : 16384+(j-16384)=j := by omega
  have ok:=List.all_eq_true.mp certificate16384 (j-16384) (List.mem_range.mpr lt)
  exact ⟨route16384 (j-16384), by simpa only [audit16384,same] using ok⟩
private def route16512Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2066401006264010222640102426401004c6401006464010032a4010058a401 else 0x1505401030194010092940101451401015114010292140103c01401000d6401) else (if k<3 then 0x88b40101113401002c34010038340101c03401038034010003d40100c25401 else 0xc48c0100c88c0101308c0103208c0101640c010002f4010003740101207401)) else (if k<6 then (if k<5 then 0x1112c01001c2c0100382c0101c02c010088cc01008c4c0103104c01004c8c01 else 0x183c0100883c0103003c0102221c0103401c0103801c0100036c010088ac01) else (if k<7 then 0x1401c820140348200027c0101007c010002bc010080bc0100093c0100223c01 else 0x15c820000f482000174820100748200207482002c14820105148200243482))) else (if k<12 then (if k<10 then (if k<9 then 0x202a602000001a0024026820000ce820044448200055482004154820000cc82 else 0x3224202002362020123420200226a020082ca020043620201c04a0202302602) else (if k<11 then 0x9c8202000ea6110031661100c196110302561101580e1102a40e1102c60202 else 0x302561901580e1902a40e190236020202a60202002e220200ae0202008e8202)) else (if k<14 then (if k<13 then 0x351020202c222020268220200c82a0201c80a02000ea6190031661900c19619 else 0x4c260a0202c60a0011c60a0041660a00406e0a0034460a0243220203412202) else (if k<15 then 0x47420a004d420a0202a60a0200ae0a00000608000005d0001c860a02c4060a else 0x22ca0a0101ca0a0082ca0a0180ca0a0009ca0a0141428a01c04a0a002c4a0a))))
def route16512 (i : Nat) := (route16512Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit16512 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (16512+x)) (route16512 x)
private theorem certificate16512 : (List.range 128).all audit16512=true := by decide +kernel
private theorem block16512 (j : Nat) (low : 16512≤j) (high : j<16640) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-16512<128 := by omega
  have same : 16512+(j-16512)=j := by omega
  have ok:=List.all_eq_true.mp certificate16512 (j-16512) (List.mem_range.mpr lt)
  exact ⟨route16512 (j-16512), by simpa only [audit16512,same] using ok⟩
private def route16640Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0xd5a1102c6020a005d020a00cc028a0322420a0023620a0123420a0111c20a else 0x2e220a00ae020a008e820a009c820a00ac0a0a0301aa1100c26a1100329a11) else (if k<3 then 0xc82a0a01c80a0a0301aa1900c26a1900329a19000d5a190236020a02a6020a else 0x243220a0341220a0351020a02c2220a0159020a02c8220a01c9020a00c9820a)) else (if k<6 then (if k<5 then 0x22ca120028ca120009ca12013442120202a6120240269200c196120041c612 else 0x164321902983211016432110000096801643212006c2212032242120222c212) else (if k<7 then 0xc1961a00406e1a036022120268221202c8221202c8821200c9821202983219 else 0x222c21a0022ca1a0028ca1a0009ca1a0360421a0141429a0164421a02c0861a))) else (if k<12 then (if k<10 then (if k<9 then 0x2c8821a00c9821a002e221a009c821a00ac0a1a0164321a006c221a0322421a else 0x22ca220028ca22000d5a220202a6220360221a0351021a0268221a02c8221a) else (if k<11 then 0xc9000000c580268c2110194c21101643222005d0222032242220222c222 else 0x268222202c8222202c8822200c982220268c2190194c2190236022200ac0a22)) else (if k<14 then (if k<13 then 0x9ca2a0049c22a004d422a0200ae2a00000e38036022220341222203510222 else 0x164322a006c222a00cc02aa0322422a0123422a0111c22a0022ca2a0101ca2a) else (if k<15 then 0x268222a02c8222a02c8822a00c9822a0236022a009c822a00ac0a2a00000f48 else 0x14142b20086c23200c642320008ae32024026b2025406320360222a0341222a))))
def route16640 (i : Nat) := (route16640Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit16640 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (16640+x)) (route16640 x)
private theorem certificate16640 : (List.range 128).all audit16640=true := by decide +kernel
private theorem block16640 (j : Nat) (low : 16640≤j) (high : j<16768) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-16640<128 := by omega
  have same : 16640+(j-16640)=j := by omega
  have ok:=List.all_eq_true.mp certificate16640 (j-16640) (List.mem_range.mpr lt)
  exact ⟨route16640 (j-16640), by simpa only [audit16640,same] using ok⟩
private def route16768Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0xae0232008e823201ab02110257021102c6023200236232012342320082ca32 else 0x159023201c9023200c82a3201c80a3201ab02190257021902a60232002e2232) else (if k<3 then 0x22ca3a0009ca3a0134423a004d423a0200ae3a024322320341223202c22232 else 0x406e420014c6420268223a02c8223a02c8823a00c9823a0164323a0322423a)) else (if k<6 then (if k<5 then 0x2808e42000011a0035006420234064202540642004c264200206e4200416642 else 0x111c24200226a420022ca420101ca420082ca420180ca420202a6420200ae42) else (if k<7 then 0x8e8242009c824200ac0a4202c60242005d0242032242420123424201314242 else 0x2c8824200c9824200c82a4201c80a420236024202a60242002e224200ae0242))) else (if k<12 then (if k<10 then (if k<9 then 0x340464a02432242034122420351024202c22242026822420159024202c82242 else 0x8e824a006c224a0322424a0101ca4a0028ca4a000d5a4a006c424a024026ca) else (if k<11 then 0x6c4252000013c00360224a0268224a02c8224a01c9024a02c8824a00c9824a else 0x9c825201643252006c225200cc02d2032242520222c2520022ca52000d5a52)) else (if k<14 then (if k<13 then 0xceda0041c65a036022520268225202c8225201c9025202c8825200c98252 else 0x322425a0222c25a0022ca5a0180ca5a0028ca5a0009ca5a0200ae5a02c0865a) else (if k<15 then 0x351025a0268225a02c8225a02c8825a00c9825a002e225a0164325a006c225a else 0x9ca62036042620049c26201c442620202a66200c196620000cee20360225a))))
def route16768 (i : Nat) := (route16768Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit16768 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (16768+x)) (route16768 x)
private theorem certificate16768 : (List.range 128).all audit16768=true := by decide +kernel
private theorem block16768 (j : Nat) (low : 16768≤j) (high : j<16896) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-16768<128 := by omega
  have same : 16768+(j-16768)=j := by omega
  have ok:=List.all_eq_true.mp certificate16768 (j-16768) (List.mem_range.mpr lt)
  exact ⟨route16768 (j-16768), by simpa only [audit16768,same] using ok⟩
private def route16896Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2c8826200c9826200ae0262009c8262006c2262032242620222c2620028ca62 else 0x222c26a0022ca6a0009ca6a0202c66a03602262034122620268226202c82262) else (if k<3 then 0x268226a02c8226a01c9026a02c8826a00c9826a00ac0a6a0164326a0322426a else 0x9c8272006c2272032242720222c2720200ae7200188e7202c086720360226a)) else (if k<6 then (if k<5 then 0x6c67a0014c67a034122720268227202c8227200c98272002e2272008e8272 else 0x24026fa0350067a0234067a004c267a0011c67a00206e7a0000cefa01404e7a) else (if k<7 then 0x14142fa002642fa0086c27a0047427a0202a67a02202e7a02808e7a0008ae7a else 0x123427a0131427a00226a7a0022ca7a0101ca7a0082ca7a0180ca7a0009ca7a))) else (if k<12 then (if k<10 then (if k<9 then 0x2e227a00ae027a008e827a009c827a02c6027a006c227a005d027a00cc02fa else 0x2c8227a01c9027a02c8827a00c9827a00c82a7a01c80a7a0236027a02a6027a) else (if k<11 then 0x282a8201a80a0203808a020360227a0243227a0341227a0351027a02c2227a else 0x1810000ea6210031662100c196210302562101580e2102a40e2103a00a02)) else (if k<14 then (if k<13 then 0x1580e2902a40e290282828203908202000ba20200198282008b820203202a02 else 0xc196310302563101580e3102a40e31000ea6290031662900c1962903025629) else (if k<15 then 0x302563901580e3902a40e39002b22020039220201390202000ea63100316631 else 0x1a80a0a03808a0a00388a0a0009aa0a03a20202000ea6390031663900c19639))))
def route16896 (i : Nat) := (route16896Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit16896 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (16896+x)) (route16896 x)
private theorem certificate16896 : (List.range 128).all audit16896=true := by decide +kernel
private theorem block16896 (j : Nat) (low : 16896≤j) (high : j<17024) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-16896<128 := by omega
  have same : 16896+(j-16896)=j := by omega
  have ok:=List.all_eq_true.mp certificate16896 (j-16896) (List.mem_range.mpr lt)
  exact ⟨route16896 (j-16896), by simpa only [audit16896,same] using ok⟩
private def route17024Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x1b280301aa2100c26a2100001b0000329a21000d5a2103a00a0a01380a0a else 0xd5a290390820a0238820a000ba20a0019828a0298820a008b820a03202a0a) else (if k<3 then 0xd5a310232820a0203a20a0213820a0311820a0301aa2900c26a2900329a29 else 0xd5a390238220a002b220a0039220a0139020a0301aa3100c26a3100329a31)) else (if k<6 then (if k<5 then 0x164322100282a9201380a1200329a1200388a120009aa1203a2020a0301aa39 else 0x3118212029832290164322903908212023882120298821203202a1202983221) else (if k<7 then 0x164323900001d80023822120298323101643231029832120232821202138212 else 0x8b821a03202a1a00282a9a00282b1a00282b9a00329a1a00388a1a0009aa1a))) else (if k<12 then (if k<10 then (if k<9 then 0x298321a0232821a0213821a0311821a0282829a0390821a0238821a0298821a else 0x1380a2200329a2200388a220009aa2203a2021a0238221a0039221a0139021a) else (if k<11 then 0x268c2290194c2290238822200198322029882220268c2210194c22100282aa2 else 0x1f58023822220268c2310194c23102983222023282220213822203118222)) else (if k<14 then (if k<13 then 0x238822a001982aa0298822a0000203800329a2a00388a2a0009aa2a00001f80 else 0x1a80a3203808a3200388a32000021380238222a0298322a0232822a0390822a) else (if k<15 then 0x3908232000ba232001982b2008b823201ab02210257022103a00a3200282ab2 else 0x3a2023202570239002b22320039223201ab02310257023101ab022902570229))))
def route17024 (i : Nat) := (route17024Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17024 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17024+x)) (route17024 x)
private theorem certificate17024 : (List.range 128).all audit17024=true := by decide +kernel
private theorem block17024 (j : Nat) (low : 17024≤j) (high : j<17152) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17024<128 := by omega
  have same : 17024+(j-17024)=j := by omega
  have ok:=List.all_eq_true.mp certificate17024 (j-17024) (List.mem_range.mpr lt)
  exact ⟨route17024 (j-17024), by simpa only [audit17024,same] using ok⟩
private def route17152Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x390823a0238823a0298823a008b823a00282aba00329a3a00388a3a0009aa3a else 0x1a80a4203808a4200388a420009aa420238223a0298323a0232823a0213823a) else (if k<3 then 0x2988242008b824203202a420000221003a00a4200282ac200282b4201380a42 else 0x23282420203a24202138242031182420390824202388242000ba242001982c2)) else (if k<6 then (if k<5 then 0x329a4a00388a4a0009aa4a03a2024202382242002b22420039224201390242 else 0x213824a0311824a0390824a0238824a0298824a008b824a03202a4a00282aca) else (if k<7 then 0x282ad200329a5200388a520009aa520238224a0139024a0298324a0232824a else 0x39225202983252023282520213825203908252023882520298825200002330))) else (if k<12 then (if k<10 then (if k<9 then 0x238825a001982da0298825a00282ada00329a5a00388a5a0009aa5a02382252 else 0x388a620009aa620238225a0039225a0298325a0232825a0213825a0390825a) else (if k<11 then 0x31182620390826202388262001982e20298826200282ae200329a6203808a62 else 0x1380a6a00329a6a00388a6a0238226200392262029832620232826202138262)) else (if k<14 then (if k<13 then 0x213826a0311826a0390826a0238826a001982ea0298826a03a00a6a00282aea else 0x8b827200282af200329a7200388a720238226a0039226a0298326a0232826a) else (if k<15 then 0x23822720139027202983272023282720390827202388272001982f202988272 else 0x3202a7a03a00a7a00282afa01380a7a01a80a7a03808a7a00388a7a0009aa7a))))
def route17152 (i : Nat) := (route17152Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17152 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17152+x)) (route17152 x)
private theorem certificate17152 : (List.range 128).all audit17152=true := by decide +kernel
private theorem block17152 (j : Nat) (low : 17152≤j) (high : j<17280) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17152<128 := by omega
  have same : 17152+(j-17152)=j := by omega
  have ok:=List.all_eq_true.mp certificate17152 (j-17152) (List.mem_range.mpr lt)
  exact ⟨route17152 (j-17152), by simpa only [audit17152,same] using ok⟩
private def route17280Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x139027a0203a27a0213827a0311827a0390827a000ba27a0298827a008b827a else 0xc196490302564901580e4902a40e4903a2027a0238227a002b227a0039227a) else (if k<3 then 0x31665100c196510302565101580e5102a40e5100002598000ea64900316649 else 0xd5a49000ea6590031665900c196590302565901580e5902a40e59000ea651)) else (if k<6 then (if k<5 then 0x329a51000d5a510330028a00002740000027680301aa4900c26a4900329a49 else 0x2983249016432490301aa5900c26a5900329a59000d5a590301aa5100c26a51) else (if k<7 then 0x268c2490194c249000028480298325901643259029832510164325103300292 else 0x2570249033002aa00002a480268c2590194c2590268c2510194c251033002a2))) else (if k<12 then (if k<10 then (if k<9 then 0x1ab02590257025901ab025102570251033002b2000028f800002a0801ab0249 else 0x33002fa033002da033002d200002bd8033002ca033002c200002b3800002910) else (if k<11 then 0x1580e6902a40e69000ea6610031666100c196610302566101580e6102a40e61 else 0xea6710031667100c196710302567101580e7102a40e710031666900c19669)) else (if k<14 then (if k<13 then 0x329a61000d5a61000ea6790031667900c196790302567901580e7902a40e79 else 0xc26a7100329a71000d5a710301aa6900329a69000d5a690301aa6100c26a61) else (if k<15 then 0x164326902983261016432610301aa7900c26a7900329a79000d5a790301aa71 else 0x194c2690268c2610194c2610298327901643279029832710164327102983269))))
def route17280 (i : Nat) := (route17280Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17280 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17280+x)) (route17280 x)
private theorem certificate17280 : (List.range 128).all audit17280=true := by decide +kernel
private theorem block17280 (j : Nat) (low : 17280≤j) (high : j<17408) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17280<128 := by omega
  have same : 17280+(j-17280)=j := by omega
  have ok:=List.all_eq_true.mp certificate17280 (j-17280) (List.mem_range.mpr lt)
  exact ⟨route17280 (j-17280), by simpa only [audit17280,same] using ok⟩
private def route17408Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x257027101ab026901ab0261025702610268c2790194c2790268c2710194c271 else 0x32300f2031220f20303317a0312317a0332117a01ab02790257027901ab0271) else (if k<3 then 0x30320ea031220ea011320f2013300f2031300f2012320f2030320f2032120f2 else 0x21320e2012320e2030320e2032300e2013220e2031220e2011320ea013300ea)) else (if k<6 then (if k<5 then 0x12320da030320da032300da013220da031220da011320e2013300e2031300e2 else 0x23300d2030320d2032300d2013220d2031220d2011320da013300da003320da) else (if k<7 then 0x13300ca030320ca032300ca013220ca031220ca011320d2013300d2031300d2 else 0x3303132011320ba031120ba013300ba023120ba013220ba031220ba03321142))) else (if k<12 then (if k<10 then (if k<9 then 0x31120aa013300aa030320aa032120aa032300aa013220aa031220aa03311132 else 0x31300a2021320a2023120a2030320a2032300a2013220a2031220a2011320aa) else (if k<11 then 0x133009a0313009a0233009a0303209a0323009a0312209a011320a2031120a2 else 0x12a90fa02a910fa029830fa011320920133009203230092031220920113209a)) else (if k<14 then (if k<13 then 0x38820f202a820f2013900f2021a20f2023a00f2039100f20099917a0189917a else 0x3a80f2019180f2011380f2031180f2012380f2019900f2038900f202b800f2) else (if k<15 then 0x9908f2028828f2020a28f2022a08f202a028f2030228f2018980f200a8a0f2 else 0x3888f2002a88f2009188f2018188f200b088f200a0a8f2002388f20022a8f2))))
def route17408 (i : Nat) := (route17408Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17408 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17408+x)) (route17408 x)
private theorem certificate17408 : (List.range 128).all audit17408=true := by decide +kernel
private theorem block17408 (j : Nat) (low : 17408≤j) (high : j<17536) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17408<128 := by omega
  have same : 17408+(j-17408)=j := by omega
  have ok:=List.all_eq_true.mp certificate17408 (j-17408) (List.mem_range.mpr lt)
  exact ⟨route17408 (j-17408), by simpa only [audit17408,same] using ok⟩
private def route17536Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x32a0ea019900ea038900ea038820ea02a820ea021a20ea039100ea038120ea else 0x22a08ea02a028ea00a8a0ea0288a0ea002aa0ea019180ea011380ea012380ea) else (if k<3 then 0x210a8ea0022a8ea0220a8ea022288ea00b808ea028828ea02a808ea020a28ea else 0x3888ea000aa8ea002a88ea009188ea0081a8ea00a0a8ea010388ea002388ea)) else (if k<6 then (if k<5 then 0x3b00e2021a20e2023a00e2019300e2039100e2038120e2038220e2000b88ea else 0x19900e2038900e2008b20e2039800e200ba00e2038820e200aa20e202a820e2) else (if k<7 then 0xb880e200a8a0e2003a80e2019180e2011380e2003380e2012380e20032a0e2 else 0x20a28e2022a08e200a228e202a028e202a208e2030228e2018980e2019880e2))) else (if k<12 then (if k<10 then (if k<9 then 0x22288e2009908e200b808e2029808e2008a28e2028828e200aa08e202a808e2 else 0xb088e200a0a8e200a288e202a088e2010388e2002388e2012288e20022a8e2) else (if k<11 then 0x2a820da003a20da021a20da039100da002a88e2020a88e2009188e2018188e2 else 0x228a0da019180da011380da003380da012380da019900da038900da038820da)) else (if k<14 then (if k<13 then 0x30228da018980da019880da00b880da008aa0da00a8a0da002aa0da020aa0da else 0x220a8da009908da028828da020a28da022a08da019108da02a208da012308da) else (if k<15 then 0x2a088da010388da002388da0210a8da023088da012288da0022a8da0202a8da else 0x9a8da003888da0208a8da002a88da009188da018188da00b088da00a288da))))
def route17536 (i : Nat) := (route17536Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17536 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17536+x)) (route17536 x)
private theorem certificate17536 : (List.range 128).all audit17536=true := by decide +kernel
private theorem block17536 (j : Nat) (low : 17536≤j) (high : j<17664) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17536<128 := by omega
  have same : 17536+(j-17536)=j := by omega
  have ok:=List.all_eq_true.mp certificate17536 (j-17536) (List.mem_range.mpr lt)
  exact ⟨route17536 (j-17536), by simpa only [audit17536,same] using ok⟩
private def route17664Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x38820d203a800d202a820d2019300d2039100d2038120d203a020d2010988da else 0x2a0a0d2011380d2012380d20032a0d2019900d2038900d2028920d200ba00d2) else (if k<3 then 0x32028d20089a0d2019880d200b880d200a8a0d20288a0d2003a80d2019180d2 else 0xaa08d2028a08d2011908d2020a28d2022a08d202a028d2012308d2030228d2)) else (if k<6 then (if k<5 then 0xa0a8d2011188d2010388d2002388d2012288d20022a8d2022288d2028828d2 else 0x3888d2000aa8d2002a88d2020a88d2009188d2018188d20081a8d200b088d2) else (if k<7 then 0x38900ca038820ca02a820ca022b00ca021a20ca039100ca0009a8d2000b88d2 else 0x18980ca00a8a0ca019180ca00a2a0ca011380ca012380ca0032a0ca019900ca))) else (if k<12 then (if k<10 then (if k<9 then 0x22288ca009908ca029808ca028828ca02a808ca020a28ca022a08ca030228ca else 0x18188ca00b088ca00a0a8ca02a088ca010388ca002388ca0022a8ca0202a8ca) else (if k<11 then 0x281b0c200b0b0c202a910c2000b88ca003888ca000aa8ca002a88ca009188ca else 0x38120ba022888c2022198c2003298c20220a8c2021a18c20099914201899142)) else (if k<14 then (if k<13 then 0x19900ba018920ba038900ba028920ba02b800ba038820ba02a820ba021a20ba else 0x20a28ba022a08ba019108ba02a028ba018980ba00a8a0ba003a80ba012380ba) else (if k<15 then 0x210a8ba0022a8ba0202a8ba0220a8ba009908ba00b808ba029808ba028828ba else 0x2a88ba009188ba018188ba0081a8ba00b088ba00a0a8ba00a288ba002388ba))))
def route17664 (i : Nat) := (route17664Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17664 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17664+x)) (route17664 x)
private theorem certificate17664 : (List.range 128).all audit17664=true := by decide +kernel
private theorem block17664 (j : Nat) (low : 17664≤j) (high : j<17792) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17664<128 := by omega
  have same : 17664+(j-17664)=j := by omega
  have ok:=List.all_eq_true.mp certificate17664 (j-17664) (List.mem_range.mpr lt)
  exact ⟨route17664 (j-17664), by simpa only [audit17664,same] using ok⟩
private def route17792Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x23820aa023a00aa019300aa038120aa01a220aa022888b2022198b20208a8ba else 0x19900aa038900aa038820aa00aa20aa028a20aa02a820aa030920aa021a20aa) else (if k<3 then 0x2a028aa02a208aa012308aa030228aa018980aa00a8a0aa011380aa012380aa else 0x8a28aa028828aa00aa08aa02a808aa020a28aa022a08aa019108aa00a228aa)) else (if k<6 then (if k<5 then 0x3a8aa002388aa012288aa0022a8aa022288aa008b08aa019808aa029808aa else 0xaa8aa002a88aa009188aa018188aa0081a8aa00b088aa00a0a8aa010388aa) else (if k<7 then 0x3b00a2003a20a2021a20a2023a00a2038120a2038220a2000b88aa011888aa else 0x38900a2028920a200ba00a2038820a200aa20a2028a20a202a820a202aa00a2))) else (if k<12 then (if k<10 then (if k<9 then 0x18980a200a8a0a20288a0a200aa80a2019180a200a2a0a2011380a2019900a2 else 0x2a808a2020a28a2022a08a2019108a200a228a2028228a202a028a2032208a2) else (if k<11 then 0x2388a20210a8a20022a8a20220a8a2009908a2008a28a2028828a200aa08a2 else 0x8388a200b088a20082a8a200a0a8a200a288a2011188a2012188a20003a8a2)) else (if k<14 then (if k<13 then 0x391009a0381209a003888a20208a8a2002a88a2020a88a2009188a2018188a2 else 0x28a209a02a8209a02aa009a0219209a021a209a0238209a023a009a0193009a) else (if k<15 then 0x123809a0199009a0189209a0389009a01b8009a00ba009a0388209a00aa209a else 0xb8809a00a8a09a0288a09a00aa809a0191809a0381809a02a0a09a0113809a))))
def route17792 (i : Nat) := (route17792Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17792 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17792+x)) (route17792 x)
private theorem certificate17792 : (List.range 128).all audit17792=true := by decide +kernel
private theorem block17792 (j : Nat) (low : 17792≤j) (high : j<17920) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17792<128 := by omega
  have same : 17792+(j-17792)=j := by omega
  have ok:=List.all_eq_true.mp certificate17792 (j-17792) (List.mem_range.mpr lt)
  exact ⟨route17792 (j-17792), by simpa only [audit17792,same] using ok⟩
private def route17920Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x191089a00a2289a02a0289a02a2089a0302289a0322089a0189809a0198809a else 0xb8089a0298089a008a289a0288289a00aa089a02a8089a020a289a022a089a) else (if k<3 then 0x111889a0103889a0023889a0122889a0022a89a0222889a0099089a008b089a else 0xaa89a002a889a020a889a0091889a0181889a00b0889a00a0a89a00a2889a)) else (if k<6 then (if k<5 then 0xba00920388209202a8209202aa0092019300920381209203a02092000b889a else 0x2a0a092011380920311809200338092012380920230a0920199009203890092) else (if k<7 then 0xaa089202a80892022a08920191089202a028920189809200a8a09201918092 else 0x23088920022a8920220a8920222889200990892008b089200b8089202882892))) else (if k<12 then (if k<10 then (if k<9 then 0x298308a003888920208a892002a88920181889201038892002388920210a892 else 0x32988a0191190a0119910a0228a08a00b0b08a0033808a0032a08a02a9108a) else (if k<11 then 0x26c00fa026510fa030c30fa025818fa034820fa00f030fa0088b90a0228888a else 0x14894fa003884fa010cd0fa002cc0fa0025c0fa002ac0fa0030f0fa025c00fa)) else (if k<14 then (if k<13 then 0x2c44fa030444fa022444fa0030c4fa004584fa002c84fa003484fa022c04fa else 0xc188f202e008f202c900f202c820f2016900f2034900f2025820f20045557a) else (if k<15 then 0xf400f2007420f200a488f2002780f2012d00f2021c20f2020e20f2021620f2 else 0x1e40f202c048f201c0c0f202c140f2024340f2020268f2004780f201d400f2))))
def route17920 (i : Nat) := (route17920Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit17920 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (17920+x)) (route17920 x)
private theorem certificate17920 : (List.range 128).all audit17920=true := by decide +kernel
private theorem block17920 (j : Nat) (low : 17920≤j) (high : j<18048) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-17920<128 := by omega
  have same : 17920+(j-17920)=j := by omega
  have ok:=List.all_eq_true.mp certificate17920 (j-17920) (List.mem_range.mpr lt)
  exact ⟨route17920 (j-17920), by simpa only [audit17920,same] using ok⟩
private def route18048Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x1c024f20088a4f20044c8f2004468f20054c0f202c440f2004740f2000ec0f2 else 0x1c404f2004704f2004624f2000784f2003424f202c00cf201c084f2004384f2) else (if k<3 then 0x2d100ea036020ea008c44f2028444f20041c4f20042c4f2024244f200034cf2 else 0x13500ea003700ea021620ea014888ea00c128ea02e008ea014380ea034820ea)) else (if k<6 then (if k<5 then 0x1e400ea02e400ea035400ea034600ea000e88ea001c28ea00b408ea002e80ea else 0xac8ea0002e8ea0022c8ea008948ea000b48ea0181c0ea01d400ea00f400ea) else (if k<7 then 0x1740ea004168ea01c0c0ea0142c0ea0042e0ea014860ea02c140ea024340ea else 0x4468ea005c40ea004660ea024460ea003448ea000ec0ea0025c0ea001e40ea))) else (if k<12 then (if k<10 then (if k<9 then 0xc02cea02c00cea01c084ea0041a4ea01d004ea0200acea00882cea02220cea else 0x4624ea001c0cea002c0cea00142cea00340cea00062cea00242cea003424ea) else (if k<11 then 0x16cea00034cea03004cea00026cea00442cea004584ea004684ea005c04ea else 0x6b00e2035100e200046cea001c44ea028444ea000664ea020464ea01c044ea)) else (if k<14 then (if k<13 then 0x4988e202c028e201c180e201d080e202c900e201d800e201c820e200ca20e2 else 0xb480e2008e20e202ac00e2001e20e2021e00e201b400e2039400e2021620e2) else (if k<15 then 0x7500e2017400e2007420e2034600e2036400e2008628e200a608e2003428e2 else 0x2268e2020268e2004c88e2015c00e2034c00e200f400e201e400e202e400e2))))
def route18048 (i : Nat) := (route18048Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18048 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18048+x)) (route18048 x)
private theorem certificate18048 : (List.range 128).all audit18048=true := by decide +kernel
private theorem block18048 (j : Nat) (low : 18048≤j) (high : j<18176) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18048<128 := by omega
  have same : 18048+(j-18048)=j := by omega
  have ok:=List.all_eq_true.mp certificate18048 (j-18048) (List.mem_range.mpr lt)
  exact ⟨route18048 (j-18048), by simpa only [audit18048,same] using ok⟩
private def route18176Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x4ac0e200c1c0e20142c0e20042e0e202c140e2024340e20001e8e200a248e2 else 0x1c48e2000ec0e20085c0e20025c0e2000f40e2001e40e2001740e202c048e2) else (if k<3 then 0x2220ce20088a4e2011184e20044c8e2004468e2005c40e2004660e2024640e2 else 0x142ce200062ce2001684e200c02ce202c00ce201c084e201c024e20080ace2)) else (if k<6 then (if k<5 then 0xc484e2004584e2004684e2005504e2004704e2004624e2001c0ce2000c2ce2 else 0x5c4e2028444e20041c4e2015044e200034ce200026ce20002e4e2020344e2) else (if k<7 then 0x24b00da015820da034820da01c120da01e020da034300da026300da034220da else 0xc0a8da0041a8da00c128da00c8a0da01c180da01d080da02c900da02c820da))) else (if k<12 then (if k<10 then (if k<9 then 0x9c80da002e80da003580da029c00da001e20da020e20da003700da00c188da else 0x35400da007420da034600da000e88da009488da00a488da003488da003428da) else (if k<11 then 0x21e0da030260da004f00da015c00da034c00da004e20da00f400da02e400da else 0x24340da034240da0001e8da0030c8da000b48da020268da022248da0029c0da)) else (if k<14 then (if k<13 then 0x11c40da001e40da02c048da00c1c0da0142c0da0042e0da02c140da02e040da else 0x19084da004468da0046c0da004660da001c48da000ec0da0085c0da0025c0da) else (if k<15 then 0x50a4da01c024da00908cda0001acda00308cda0002acda00112cda02220cda else 0xc02cda02c00cda01402cda03400cda00d084da01c084da005184da0041a4da))))
def route18176 (i : Nat) := (route18176Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18176 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18176+x)) (route18176 x)
private theorem certificate18176 : (List.range 128).all audit18176=true := by decide +kernel
private theorem block18176 (j : Nat) (low : 18176≤j) (high : j<18304) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18176<128 := by omega
  have same : 18176+(j-18176)=j := by omega
  have ok:=List.all_eq_true.mp certificate18176 (j-18176) (List.mem_range.mpr lt)
  exact ⟨route18176 (j-18176), by simpa only [audit18176,same] using ok⟩
private def route18304Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x6424da001c0cda00842cda00142cda00340cda00062cda003424da020624da else 0x3004cda00026cda0001e4da0002e4da004684da014504da004704da004624da) else (if k<3 then 0x34220d2000c4cda0084c4da00484cda004944da007044da004264da00016cda else 0xc128d202c028d2034028d200c1a0d202d100d201c220d2034300d2026300d2)) else (if k<6 then (if k<5 then 0x1c28d2021c20d2021e00d2019600d2039400d200b600d20041a8d2034808d2 else 0xc700d201d400d200f400d202e400d2007500d2007420d2034600d2026420d2) else (if k<7 then 0x24340d2034240d2000ac8d2030068d20181c0d20021e0d2012860d2015c00d2 else 0x1e40d2001740d202c048d2014068d200c1c0d201c0c0d20142c0d202e040d2))) else (if k<12 then (if k<10 then (if k<9 then 0x25440d2004660d2024460d2001c48d2000ec0d20085c0d20025c0d20016c0d2 else 0x3002cd202220cd20088a4d2021304d2004468d20054c0d20046c0d2004740d2) else (if k<11 then 0x3400cd20041a4d201c024d200188cd200380cd202802cd200112cd201102cd2 else 0x4704d2004624d2001c0cd2000c2cd200142cd200062cd200488cd202c00cd2)) else (if k<14 then (if k<13 then 0x2c044d2005144d200016cd200026cd20002e4d2001344d200c484d2004684d2 else 0x5c4d2003444d2030444d2020464d200c04cd200406cd20042c4d2006844d2) else (if k<15 then 0x2c900ca025820ca034820ca02d100ca034300ca026300ca036200ca000c4cd2 else 0x35400ca003488ca001c28ca003428ca023420ca02c028ca014380ca01c900ca))))
def route18304 (i : Nat) := (route18304Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18304 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18304+x)) (route18304 x)
private theorem certificate18304 : (List.range 128).all audit18304=true := by decide +kernel
private theorem block18304 (j : Nat) (low : 18304≤j) (high : j<18432) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18304<128 := by omega
  have same : 18304+(j-18304)=j := by omega
  have ok:=List.all_eq_true.mp certificate18304 (j-18304) (List.mem_range.mpr lt)
  exact ⟨route18304 (j-18304), by simpa only [audit18304,same] using ok⟩
theorem solution (j : Nat) (low : 16384≤j) (high : j<18432) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by
  by_cases cut : j<17408
  ·
    by_cases cut : j<16896
    ·
      by_cases cut : j<16640
      ·
        by_cases cut : j<16512
        ·
          exact block16384 j (by omega) (by omega)
        ·
          exact block16512 j (by omega) (by omega)
      ·
        by_cases cut : j<16768
        ·
          exact block16640 j (by omega) (by omega)
        ·
          exact block16768 j (by omega) (by omega)
    ·
      by_cases cut : j<17152
      ·
        by_cases cut : j<17024
        ·
          exact block16896 j (by omega) (by omega)
        ·
          exact block17024 j (by omega) (by omega)
      ·
        by_cases cut : j<17280
        ·
          exact block17152 j (by omega) (by omega)
        ·
          exact block17280 j (by omega) (by omega)
  ·
    by_cases cut : j<17920
    ·
      by_cases cut : j<17664
      ·
        by_cases cut : j<17536
        ·
          exact block17408 j (by omega) (by omega)
        ·
          exact block17536 j (by omega) (by omega)
      ·
        by_cases cut : j<17792
        ·
          exact block17664 j (by omega) (by omega)
        ·
          exact block17792 j (by omega) (by omega)
    ·
      by_cases cut : j<18176
      ·
        by_cases cut : j<18048
        ·
          exact block17920 j (by omega) (by omega)
        ·
          exact block18048 j (by omega) (by omega)
      ·
        by_cases cut : j<18304
        ·
          exact block18176 j (by omega) (by omega)
        ·
          exact block18304 j (by omega) (by omega)
#print axioms solution

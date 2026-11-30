-- Prove2me | solution 1 for Hlawka330.advB2Span5p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:17:35.30419+00:00
-- url     : https://prove2.me/submissions/0ad7729a-ced3-4b71-8642-8ad75802ed10

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span5N128 : supportGridAdverse375BLower330B2Span5N128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 14000
set_option Elab.async false

namespace HlawkaSchatten.DiagonalCutoff4

private theorem middlePrimalMainLeNorm {p : ℝ} (hp : 1 ≤ p) (X : Matrix3)
    (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool) (i : Fin 3) :
    signedPair X signs i (orders i 0) ≤ lpNorm p (pair X i) := by
  calc
    _ ≤ |signedPair X signs i (orders i 0)| := le_abs_self _
    _ = |pair X i (orders i 0)| := abs_signedPair X signs i (orders i 0)
    _ ≤ lpNorm p (pair X i) := by
      simpa [Real.norm_eq_abs] using norm_apply_le_lpNorm hp (pair X i) (orders i 0)

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_adv330B2Span5p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_0_valid : cap_adv330B2Span5p5_0_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4893569254687/5000000000000:ℚ),(9523749/100000000:ℚ),(1003167/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_1_valid : cap_adv330B2Span5p5_0_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_1) (p:=(137/40:ℚ)) (caps:=![⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4893569254687/5000000000000:ℚ),(654477/12500000:ℚ),(9523749/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_2_valid : cap_adv330B2Span5p5_0_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_2) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(232762103613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002809/5000000000000:ℚ),(5266519/100000000:ℚ),(5266519/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_3_valid : cap_adv330B2Span5p5_0_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(232762103613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(5266519/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_4_valid : cap_adv330B2Span5p5_0_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4141767887861/5000000000000:ℚ),(9898951/25000000:ℚ),(4957811/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_5_valid : cap_adv330B2Span5p5_0_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_5) (p:=(137/40:ℚ)) (caps:=![⟨(232762103613/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(232762103613/2500000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1656707154561/2000000000000:ℚ),(1071763/5000000:ℚ),(9898951/25000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_6_valid : cap_adv330B2Span5p5_0_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_6) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B2Span5p5_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000009371/2000000000000:ℚ),(22431161/100000000:ℚ),(5266519/100000000:ℚ)⟩⟩

private theorem cap_adv330B2Span5p5_0_7_valid : cap_adv330B2Span5p5_0_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B2Span5p5_0_7) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(232762103613/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B2Span5p5_0 : ChartReplay 128 113 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span5N128 (by decide) (69/49:ℚ) 907805345879239662792115126011214856405331234466815892310150726089181703009068284373843516020595769124169138996197615774427301911417836462054046615041320254235513978693489427341889894874008081469048741569925401128947702743464952330078018561323680722032862914186513981743243723726658651162590904382195761446177517223676433960676303387541216464801491879173733364391513322300485017342914138389462141669777624444766831897419003926632239556121425894730694414935366798196095209902223829483903592727248630566496062212409360995941451784345281056200794845687013207508436102743758913587208464025832796775901236114814734474203776926056047380943872435739428071610170935304245533007162941289411480335121413220101649413077337853673504319182778521389536461271451310366314449827254397788994587956632183680117161964695632947993416708816892947898677948367202959014900995565114307950593568552018013801748236382205894434433617429482504006417493425357247947926209771186802744341827452417167099896041067405418784516095921001991697162760249240323532920143983397171069528970258729395018592577910915586634457723278058342890582163131122946347433588284425447779285730625001788310583295669303766284239148121657889963615912984252716065714263699083749031365546369743382886717001974783474900383818816890460692054079585733674139563668771707530738360789326988635166820353938875732910801425571905602177448890068015642150246452613470415755001377643193753330691914465149151418829549158240598056090831728934923789254418862889415938255205959326232392116010229310370007905043885758873661955686022674591749838466145934405979665128084588323689336188287498550359080080632674301167174049990403673235868838192940106253906208618388615252650207522436648548851085281114313362264180673044613781519542847985622185658719075312984874176229111338759224731800003683785917443366507840061395027414853457113337898421875492009375913184609487015379792090667765773990596419721624711308869412298882389308769114201939433402511981678039927239926391515255401198639542354466777835250477161761236630358907883233855654655258839245048729059921458022644334255562107913052468724903964819665542993338900355291120505105207948081435539408717034404015332024399006976172430512324476692486747288675697333281282013357743932565896743161738410389526481251696633241412227408326628030919915916041396765354249929170325960392318975297010011159820237709048551903781269777732598057792718224479318450541796052196903376049389431861553302336976382801529676616732465080457845116361969050467620271944520339260611788679341861553648447464919303966514178606886182046419027960376210409683760560922669555169545583984642144401435161581816013546954845294016869161117258998814552873007085358945438228731510733560638311713349379486604664933634453943296467320484139424404345276690546458023269914524244082143788746940035527379450509191995938499562590007404914985580554999590111571625491472650581337969813260378508265058001284 j.val
  caps := ![cap_adv330B2Span5p5_0_0,cap_adv330B2Span5p5_0_1,cap_adv330B2Span5p5_0_2,cap_adv330B2Span5p5_0_3,cap_adv330B2Span5p5_0_4,cap_adv330B2Span5p5_0_5,cap_adv330B2Span5p5_0_6,cap_adv330B2Span5p5_0_7]
  extra := asRow 0 0

private def leaf_adv330B2Span5p5_0_0 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3880258695438644203830787361760966963560401217330609678931196268755063568308191934716536195606693482972783119086127458864272033168118659983983790169134221632877047710620269783976852665832955731840370745945081002186078749861527400746150962725617794 (-104086613460628514541069/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_1 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3837710694421859858103865321543548162192576156465631961950465072695205380606963806275978189078407209816575535821330630809192458377835092317688582033459011764538006657229506760836044208151685993293385360704943133618878133285775730526685040365609090 (-102945277237999007937069/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_2 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3773521626516232443164814766404256314844126979789522577674663014961588645656638328871573362311741777369206634991253454859503752810389988816458140158305568925775071105462489239287098757640659697491576456246102239191746124113404694199177026304495746 (-101223428108737674981069/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_3 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3867525184189530549338043662089253641344649876927249931269392926967284049345845052569984463739774565447313458166271628139036777006089417245310018192974250230332742795153294268368359418126971243491137585904884252445355830538213846391252244522283136 (-103745039293582682016207/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_4 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3868338056823989502139014710448750988625612648152647543651819155275878843443307575641125921552399617995678080269125932837975181033109215631966640904164261016325765722400522339786844033934678796948726289798371151889563727849678877235644788765524098 (-103766849009621381355207/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_5 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3862544542065208854929445600223244980329288537907309999417496874962408012270912465407439222780085288122306542936465581744501635682873986148554317157955111462164799345704394039718536463074006048514504881923370202271508799984042542949993103666073730 (-51805718376319883899023/11645000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_6 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3775862542380007111632761412509777464656243732947246126890583192246055954901064164477651204471794710763216925281781301362927176307066441931133565629818748219783262150869851918466944587627757334845221944752197337480596681520554946443636211177603202 (-12660777559411325170773/2911250000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_7 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3851706231590121541468102870413664942863829361586696153328100250596739631202846054284638793206109294075288904310237496197675812853295663230867828604727265789970383604686019250522472120426857742207677958530459317999738495017217748442009390494892162 (-51660351031398093593661/11645000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_8 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3762338975608321826304881581500922607621449582332258214827613883149060918225423439767700625419506636268318075560908130176649154287487952735648498506680090437140901375795095276805900226115871536859121284991829625229301105586059198122503993443324034 (-100923457532177104626591/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_9 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3828801315496933804294803046478637172932383069389777330888340317457857354925588097109939237344871581732418294541956122124562233863399908095426445945179364453938055277044095112381135586221626518544024019749976787707231620520778912411333137712091266 (-102706286070573261028269/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_10 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3545218006901202882097077031247298238842634443198189723229900964309225839538547673457070174199617388746397094072775140340859761235497259121463595004131647622128569009099194142190514694049202886014810279975818154950135562788376803280419956868497538 (-101508723954051192090699/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_11 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3787728300110248033736047977858847057132917454611786299450923831417306077159708356098223668301051478525032917078019570109982701615825911957682365147191269589421612430881983697883932356382927023491193896210509990542782927427009652051158777328025730 (-203209032412954838080113/46580000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_12 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3878249278870523570657352521365313038635042217379955455013290012395828253943267339079595702400885075181989548655229245488944464792753548422170757515836900228279733672921043107661754508035469847794873872127617767447309857160000971732778957877588098 (-208065432259373493628887/46580000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_13 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3733987620116972273515577174113475596123447083232872052651366157741559415041714675777954133893960427266093087444562476397961297785522328845206546444517367518639849870477479026540813041578770402194099962296315971661634261931378297527071772832477314 (-103820862576538815333699/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_14 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3173901809126874448799933048009057083692723084730567118054726941606208986780736601273643063967014647607379383906929283441872962353267454957134891811028932417507531704823876238578021456848123479459206049863919263824371495125549872703686720387907714 (-101819028556303956027807/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_15 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3195304598687467598761555211969097405343714865900326575100692062900404520893441512910491198487034627438233988959894889835609689401038273788014449177193487764857310955596185329574420811976722830849723111479631741001927919790078015937628584334884994 (-50763637958327205746769/11645000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_16 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3863417869627396298815353899690558726053739808407915825313773915751456585444524282609213701360027317847220202876365317641922168290569952336882054656896928049915578987991042587741355090870000065869034919202473246547395511892535667615648706094137474 (-207269728980874162150167/46580000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_17 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3841927640518165945666242617406789966353755422281728671825444362253988481116562366242900375086686112779456617269629889301135530202186902413891945355039596507087703361315828449959045348224435041382225311813506186679215214655578678171975432105349250 (-103058394384027561729231/23290000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_18 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3798640427588861265221146756540258179035654067955747833411185622800514973580415107785339480820176769841340308135158518835487789388890748482688293564540868904373287145894017309678834247205602487043611762504798470602423833918596332131552335035490434 (-1018972303479398228470149/232900000000000000000000:ℚ) true)
private def leaf_adv330B2Span5p5_0_19 : ReplayLeaf 113 8 := (decodeReplayLeaf 16 3689170097875321449643985894990009529364307979805152866588600868694260318850514991675417621741409900878783360115699710431591483285795544351128970976389018605738919447443796043343008343863283510712088960497391860185840599144411420112135121554620546 (-9896072656495102939593/2329000000000000000000:ℚ) true)

private def tree_adv330B2Span5p5_0 : ChartTree 113 8 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv330B2Span5p5_0_0)
                          (.leaf leaf_adv330B2Span5p5_0_1))
                        (.leaf leaf_adv330B2Span5p5_0_2))
                      (.leaf leaf_adv330B2Span5p5_0_3))
                    (.split 0 false
                      (.leaf leaf_adv330B2Span5p5_0_4)
                      (.leaf leaf_adv330B2Span5p5_0_5)))
                  (.leaf leaf_adv330B2Span5p5_0_6))
                (.leaf leaf_adv330B2Span5p5_0_7))
              (.leaf leaf_adv330B2Span5p5_0_8))
            (.split 2 false
              (.leaf leaf_adv330B2Span5p5_0_9)
              (.leaf leaf_adv330B2Span5p5_0_10)))
          (.leaf leaf_adv330B2Span5p5_0_11))
        (.split 1 false
          (.leaf leaf_adv330B2Span5p5_0_12)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B2Span5p5_0_13)
              (.leaf leaf_adv330B2Span5p5_0_14))
            (.leaf leaf_adv330B2Span5p5_0_15))))
      (.leaf leaf_adv330B2Span5p5_0_16))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B2Span5p5_0_17)
        (.leaf leaf_adv330B2Span5p5_0_18))
      (.leaf leaf_adv330B2Span5p5_0_19))

private theorem support_adv330B2Span5p5_0 : ∀ j, ((model_adv330B2Span5p5_0.support j).witness).Valid supportGridAdverse375BLower330B2Span5N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_adv330B2Span5p5_0_0_valid : leaf_adv330B2Span5p5_0_0.Valid model_adv330B2Span5p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B2Span5p5_0_0 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_1_valid : leaf_adv330B2Span5p5_0_1.Valid model_adv330B2Span5p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span5p5_0_1 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_2_valid : leaf_adv330B2Span5p5_0_2.Valid model_adv330B2Span5p5_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B2Span5p5_0_2 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_3_valid : leaf_adv330B2Span5p5_0_3.Valid model_adv330B2Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B2Span5p5_0_3 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_4_valid : leaf_adv330B2Span5p5_0_4.Valid model_adv330B2Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B2Span5p5_0_4 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_5_valid : leaf_adv330B2Span5p5_0_5.Valid model_adv330B2Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B2Span5p5_0_5 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_6_valid : leaf_adv330B2Span5p5_0_6.Valid model_adv330B2Span5p5_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B2Span5p5_0_6 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_7_valid : leaf_adv330B2Span5p5_0_7.Valid model_adv330B2Span5p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B2Span5p5_0_7 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_8_valid : leaf_adv330B2Span5p5_0_8.Valid model_adv330B2Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B2Span5p5_0_8 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_9_valid : leaf_adv330B2Span5p5_0_9.Valid model_adv330B2Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B2Span5p5_0_9 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_10_valid : leaf_adv330B2Span5p5_0_10.Valid model_adv330B2Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B2Span5p5_0_10 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_11_valid : leaf_adv330B2Span5p5_0_11.Valid model_adv330B2Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B2Span5p5_0_11 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_12_valid : leaf_adv330B2Span5p5_0_12.Valid model_adv330B2Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B2Span5p5_0_12 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_13_valid : leaf_adv330B2Span5p5_0_13.Valid model_adv330B2Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B2Span5p5_0_13 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_14_valid : leaf_adv330B2Span5p5_0_14.Valid model_adv330B2Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B2Span5p5_0_14 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_15_valid : leaf_adv330B2Span5p5_0_15.Valid model_adv330B2Span5p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B2Span5p5_0_15 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_16_valid : leaf_adv330B2Span5p5_0_16.Valid model_adv330B2Span5p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B2Span5p5_0_16 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_17_valid : leaf_adv330B2Span5p5_0_17.Valid model_adv330B2Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B2Span5p5_0_17 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_18_valid : leaf_adv330B2Span5p5_0_18.Valid model_adv330B2Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B2Span5p5_0_18 (by decide +kernel)
private theorem leaf_adv330B2Span5p5_0_19_valid : leaf_adv330B2Span5p5_0_19.Valid model_adv330B2Span5p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B2Span5p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B2Span5p5_0_19 (by decide +kernel)

private theorem valid_adv330B2Span5p5_0 : tree_adv330B2Span5p5_0.Valid model_adv330B2Span5p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B2Span5p5_0_0_valid,leaf_adv330B2Span5p5_0_1_valid⟩,leaf_adv330B2Span5p5_0_2_valid⟩,leaf_adv330B2Span5p5_0_3_valid⟩,⟨leaf_adv330B2Span5p5_0_4_valid,leaf_adv330B2Span5p5_0_5_valid⟩⟩,leaf_adv330B2Span5p5_0_6_valid⟩,leaf_adv330B2Span5p5_0_7_valid⟩,leaf_adv330B2Span5p5_0_8_valid⟩,⟨leaf_adv330B2Span5p5_0_9_valid,leaf_adv330B2Span5p5_0_10_valid⟩⟩,leaf_adv330B2Span5p5_0_11_valid⟩,⟨leaf_adv330B2Span5p5_0_12_valid,⟨⟨leaf_adv330B2Span5p5_0_13_valid,leaf_adv330B2Span5p5_0_14_valid⟩,leaf_adv330B2Span5p5_0_15_valid⟩⟩⟩,leaf_adv330B2Span5p5_0_16_valid⟩,⟨⟨leaf_adv330B2Span5p5_0_17_valid,leaf_adv330B2Span5p5_0_18_valid⟩,leaf_adv330B2Span5p5_0_19_valid⟩⟩

theorem middlePrimal_replay_adv330B2Span5p5_0 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B2Span5p5_0.orders model_adv330B2Span5p5_0.signs := by
    simpa only [model_adv330B2Span5p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B2Span5p5_0.orders model_adv330B2Span5p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B2Span5p5_0.orders model_adv330B2Span5p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B2Span5p5_0.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B2Span5p5_0_0_valid
    · exact cap_adv330B2Span5p5_0_1_valid
    · exact cap_adv330B2Span5p5_0_2_valid
    · exact cap_adv330B2Span5p5_0_3_valid
    · exact cap_adv330B2Span5p5_0_4_valid
    · exact cap_adv330B2Span5p5_0_5_valid
    · exact cap_adv330B2Span5p5_0_6_valid
    · exact cap_adv330B2Span5p5_0_7_valid
  have hExtra : model_adv330B2Span5p5_0.extra.eval (chartPoint p X)≤model_adv330B2Span5p5_0.extra.bound := by
    simp only [model_adv330B2Span5p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B2Span5p5_0.signs i (model_adv330B2Span5p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B2Span5p5_0 p (137/40 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span5N128,support_adv330B2Span5p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B2Span5p5_0 valid_adv330B2Span5p5_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B2Span5p5_0 p ha hb X h

#print axioms solution

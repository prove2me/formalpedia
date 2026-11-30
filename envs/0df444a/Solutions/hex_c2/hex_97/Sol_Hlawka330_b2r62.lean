-- Prove2me | solution 1 for Hlawka330.b2r62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:32:49.88688+00:00
-- url     : https://prove2.me/submissions/330bc381-216f-4f5a-b93b-579fac2ec4d5

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative69d20n128 : Array (ℕ × ℕ) := #[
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

def supportGridRelative69d20n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative69d20n128[i.val]!⟩

theorem supportGridValidRelative69d20n128 : supportGridRelative69d20n128.Valid (69/49:ℚ) (69/49:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (55/16 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (55852736861/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1531609855869/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (305852736861/250000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(305852736861/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(55/16:ℚ)) ⟨305852736861, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13765719330309/10000000000000 : ℝ) ^ (55/16 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13765719330309/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(55/16:ℚ)) ⟨13765719330309, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (55/16 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2336333/1870000:ℚ),(397812093/187000000:ℚ),(361943/500000:ℚ),(55852736861/250000000000:ℚ),(1531609855869/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0620_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(988391/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_0_valid : cap_relativeHlawka330Band2Box0620_0.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_0) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(988391/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_1_valid : cap_relativeHlawka330Band2Box0620_1.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_1) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(896911/50000000:ℚ),(493921/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_2_valid : cap_relativeHlawka330Band2Box0620_2.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_2) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(988391/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_3_valid : cap_relativeHlawka330Band2Box0620_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(896911/50000000:ℚ),(182857/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_4_valid : cap_relativeHlawka330Band2Box0620_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_4) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9959752032703/10000000000000:ℚ),(1792827/100000000:ℚ),(1792827/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_5_valid : cap_relativeHlawka330Band2Box0620_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979864220203/10000000000000:ℚ),(182857/100000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_6_valid : cap_relativeHlawka330Band2Box0620_6.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_6) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0620_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989932109939/5000000000000:ℚ),(493921/50000000:ℚ),(896911/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0620_7_valid : cap_relativeHlawka330Band2Box0620_7.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0620_7) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(17039183323/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0620 : ChartReplay 128 101 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 15338388234288120432921643854389740604631768878551411248216344915007603159460794585036516497408824254623709837813052400924559605126579250147196724170623692424084636358863022567703002181873270608635188055899107198614774387521584706600264348527033558205285250664857951194728623502392538501688686791661762028101485545152553958852499536916281409288866051489973278109004690215696714154203527329452619855892363893859075232724303705246452683410897556671547974400085903993425559315193190080698916101910561958217550108597244821824430880654078959125469957016489021312082724600145243790508239964124913924217332889184967811291561300125477487341340086989657015862638957474156209609741884683904382477906867007192008415289440397912742562572690366597214123396540324219466554045664733516234964490551105118394650576737971329196796866419685104887288751359613762447712541758167536534934264331756856909693934783620999212996437494576453866908748117325886879830620621925067765048765774556017646019354297290054983964883166601993983703657560069267970779177489831655092382725817526653517887521043106736162326055038885579332410897187442446589408297902016332298564080074148893680818992107318846557197565618598144329223229848996882970912500818094055688706227037642100737613328952692616903339851617675515496932631486748069000331716536423249278267931819380342449971168876207201747539268655672308629640344506669966651717923385402237206772951465778059675199414724893463003781228184984173458342961086029589765352871052969319867641234530210416129873568573626548892057834239010990660040539678716085399932887279037886598631432957938829188636536942354891905655866232258568743308431522751749481775457735031478739824603689541243526094913314908295822621677290158775848783607449258554046680511738393246289883324055095430344263735868620283433041577738172737232804475167594823373026156019478051765130923149100179718643538635693086499481111612792455854278194991192447707165675061684200694549342342975834830609212947990303656974676036347487846320251633169317030118923095455382880387219829446623547782080501117676205660168336567676364539087721474693051799820355663982946589220142819554337170362066043491276294945980301253984095295051631628912524265226775601575025397494974085553779523488374640978086225714485798763741332750573101432691783830147374453447035299447107752869032613748307525931311974400156734218192769473408913536485373879949687703056947665026319867277228694781501835008715990902923057508803867299965607275709254237917339410965967431020319841849457564518909771600449021651906092366790612895294210040277162810578222226330276212944008746952104256480872 j.val
  caps := ![cap_relativeHlawka330Band2Box0620_0,cap_relativeHlawka330Band2Box0620_1,cap_relativeHlawka330Band2Box0620_2,cap_relativeHlawka330Band2Box0620_3,cap_relativeHlawka330Band2Box0620_4,cap_relativeHlawka330Band2Box0620_5,cap_relativeHlawka330Band2Box0620_6,cap_relativeHlawka330Band2Box0620_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 0 d) + (fun d => (-7/80:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0620_0 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3893119966886169605895472612382417993862124774126035428553402466098581565490956551692944844906966948631762676729921686947575319842146908966804294747177309186602292198881190442969350376350724694248710114341196208860935502425436519594409354751090944 (-209625497298059926840983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_1 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3902097119926541963665233356380071754297673580030325872363280550348195130638974306574820357984827825032412839178285307952851642800901891921255314238352540967100215881454840592705409077636880327821938295057506443636075849021625400647374382398214273 (-105054437871115840338729/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_2 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903060335448916439020603757153439623080659388708585313155472162774583941789496636967120961885464302329722391671290078366080866232115720970259202543163105969779839860259345743513217223631009605901698378015174532897523153376624187052169246977532162 (-105080368403850963410433/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_3 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903215106315166989719441151767942313348284593268907002777095017374850500810592085184910647447252869057496949731934754484785082985999856912119667060364056401528389559255687175504205529748584991651926771791538574383276717742782629542019535769936128 (-210169071107228173676709/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_4 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903785143408384350790920171069339253209699047714503432917271767263957916969322292930508645836105254250543880254120668297642091644865786846669954864725249266802784903687945607211641394691119698611700681306152810007919733601582026099004238109864067 (-13137485140289713141773/2921875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_5 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903188851008337654067544773708404429017471440898703555650666380971070680802862440739502610846307817396813317788416765660462039220879148728349355943150489775797966322619552786509551339413001421988797936158016148460453449801435488286728116260806915 (-52541914287287013301467/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_6 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903032908030175395401721075599619061520315578807981779403080858553189613450292306509290408770127075785013825835758723883046686389531125256093134228488647941515713995130825015177084895746256986814350852729256737362107431714572189702284286493462659 (-52539815813175058820217/11687500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_7 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3902869645864294703529973890693294934091570292492382267739577147369770230057923038030632758339903318200553711344408514808379138434896991839990792743175444121333208184751759664270036869955649367554952756696768022110919994525015719507430582966005891 (-210150468035615774382117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_8 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3901962509385178203655989844495152282553112880906695217705013708106004079120742205239456847378414986460238728281126799364308191536550018169283434909998106073462041068863961795612879085479583293532178589193312386964429671229386411355625703585407105 (-210101625458379905321253/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_9 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3902603784835715145380231435923987091824150748357347917065372415059078349903526617453230754520415878068422050476098378179305671492387756764220944889988712827121585071191602800007825484488712382987445208737206217192472461023663873500973096500699397 (-210136154663182545258753/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_10 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903422648264390973174214420919495371889659567860258020034763271305857932812116471408437533820799950501138952246353396552727234927309768955037113819209230551006594108732011405290982427469674791447631092401581124924716197316195783738356749905142023 (-26272530896672744933841/5843750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_11 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903350862921511505341987393155394963378513626112235865559763241207283406590619634450649980003864243101526105578635210634713898650200493610383822023449668209730934996197675891450024063334070640416450827131367229832625404635241336876332354438144263 (-210176381781267109321977/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0620_12 : ReplayLeaf 101 8 := (decodeReplayLeaf 16 3903109433914564938176505579409154302009346173649554526485182985378728163579830129157478520674969710526932407593913136294557242181394892442498828825362300246714215476454482778612302746083397828846824337586304153957806305051935138596873803427979527 (-210163383936179243386251/46750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0620 : ChartTree 101 8 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band2Box0620_0)
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0620_1)
        (.leaf leaf_relativeHlawka330Band2Box0620_2)))
    (.split 1 false
      (.leaf leaf_relativeHlawka330Band2Box0620_3)
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0620_4)
            (.leaf leaf_relativeHlawka330Band2Box0620_5))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0620_6)
            (.leaf leaf_relativeHlawka330Band2Box0620_7)))
        (.split 1 true
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0620_8)
              (.leaf leaf_relativeHlawka330Band2Box0620_9))
            (.leaf leaf_relativeHlawka330Band2Box0620_10))
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0620_11)
            (.leaf leaf_relativeHlawka330Band2Box0620_12)))))

private def supportIndex_relativeHlawka330Band2Box0620 {n : ℕ} (start : ℕ) (h : start+n≤101)
    (j : Fin n) : Fin 101 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0620_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0620.support (supportIndex_relativeHlawka330Band2Box0620 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0620_through101 : ∀ j : Fin 37, ((model_relativeHlawka330Band2Box0620.support (supportIndex_relativeHlawka330Band2Box0620 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0620 : ∀ j, ((model_relativeHlawka330Band2Box0620.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0620 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0620_through64 a
    rwa [hEq] at hValid
  by_cases ht101 : j.val<101
  · let a : Fin 37 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0620 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0620_through101 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0620_0_valid : leaf_relativeHlawka330Band2Box0620_0.Valid model_relativeHlawka330Band2Box0620 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0620_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_1_valid : leaf_relativeHlawka330Band2Box0620_1.Valid model_relativeHlawka330Band2Box0620 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0620_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_2_valid : leaf_relativeHlawka330Band2Box0620_2.Valid model_relativeHlawka330Band2Box0620 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0620_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_3_valid : leaf_relativeHlawka330Band2Box0620_3.Valid model_relativeHlawka330Band2Box0620 (((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0620_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_4_valid : leaf_relativeHlawka330Band2Box0620_4.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0620_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_5_valid : leaf_relativeHlawka330Band2Box0620_5.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0620_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_6_valid : leaf_relativeHlawka330Band2Box0620_6.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0620_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_7_valid : leaf_relativeHlawka330Band2Box0620_7.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0620_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_8_valid : leaf_relativeHlawka330Band2Box0620_8.Valid model_relativeHlawka330Band2Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0620_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_9_valid : leaf_relativeHlawka330Band2Box0620_9.Valid model_relativeHlawka330Band2Box0620 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0620_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_10_valid : leaf_relativeHlawka330Band2Box0620_10.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0620_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_11_valid : leaf_relativeHlawka330Band2Box0620_11.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0620_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0620_12_valid : leaf_relativeHlawka330Band2Box0620_12.Valid model_relativeHlawka330Band2Box0620 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0620) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0620_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0620 : tree_relativeHlawka330Band2Box0620.Valid model_relativeHlawka330Band2Box0620 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0620_0_valid,⟨leaf_relativeHlawka330Band2Box0620_1_valid,leaf_relativeHlawka330Band2Box0620_2_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0620_3_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0620_4_valid,leaf_relativeHlawka330Band2Box0620_5_valid⟩,⟨leaf_relativeHlawka330Band2Box0620_6_valid,leaf_relativeHlawka330Band2Box0620_7_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0620_8_valid,leaf_relativeHlawka330Band2Box0620_9_valid⟩,leaf_relativeHlawka330Band2Box0620_10_valid⟩,⟨leaf_relativeHlawka330Band2Box0620_11_valid,leaf_relativeHlawka330Band2Box0620_12_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0620 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0620.orders model_relativeHlawka330Band2Box0620.signs := by
    simpa only [model_relativeHlawka330Band2Box0620,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0620.orders model_relativeHlawka330Band2Box0620.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0620.orders model_relativeHlawka330Band2Box0620.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0620.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0620_0_valid
    · exact cap_relativeHlawka330Band2Box0620_1_valid
    · exact cap_relativeHlawka330Band2Box0620_2_valid
    · exact cap_relativeHlawka330Band2Box0620_3_valid
    · exact cap_relativeHlawka330Band2Box0620_4_valid
    · exact cap_relativeHlawka330Band2Box0620_5_valid
    · exact cap_relativeHlawka330Band2Box0620_6_valid
    · exact cap_relativeHlawka330Band2Box0620_7_valid
  have hExtra : model_relativeHlawka330Band2Box0620.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0620.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0620,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0620.signs i (model_relativeHlawka330Band2Box0620.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0620 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0620,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0620 valid_relativeHlawka330Band2Box0620
private def model_relativeHlawka330Band2Box0621 : ChartReplay 128 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 18459887026150760377629810706787441574033203566641151208005889420390961926150855620302710089003489270788398728679310912911369781254094533398564640816545223926442917549955449653828319877717263460802792017744538910802910475515638331649368096646739317247028599141871944785568002768544159601028553081763723735726389875286187564687760061863009076038380509442033861524548667425038323996933259076743374347548360447327438397988797772190952032231100258116394820482271024476390046435043656657644378362525101539758506694876159209410207054770301509155524294368691631233478030220805196622141869477627755604919620926033123917226638721588583032092252168192018905737915083761841357836985843558104579769351299814258150237690315845425141049535740065279093012899191863959983086502023217489473723934590659997685848297752400 j.val
  caps := ![cap_relativeHlawka330Band2Box0620_0,cap_relativeHlawka330Band2Box0620_1,cap_relativeHlawka330Band2Box0620_3,cap_relativeHlawka330Band2Box0620_2,cap_relativeHlawka330Band2Box0620_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0621_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3903729585303753611562529903703319070044965849742889953379210567977000802191938599312466353765595559214767646030985911801810812327616000024285783059923019776743900844218279229558186192038554244303660642658347199313442158023482811838572476904218880 (-210196774958438162090983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0621_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3903551033589154867635438337200932433635778317375583144113173452756444883130433887333088983307307910955341574533481647894663768539501592692946338978677289832169043472443050030418116992645207321939145676871418453812929008758832708478815239774118145 (-6568348699555682384581/1460937500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0621_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3902170780648480503507920001093819933166280480129787677617945281533642543599752843507303311442418976158415505838214705467612896762091829345953402679077960435027117810344383651352037481923318107132211415571282811677066469200507327463655139304169600 (-105056419939701292333659/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0621_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3902965759041081014794533699599923689138380662914837933096908024706434977646693391299909667412009380300531980159510390432115372639873307105235772401721570593667835825012746606772875009068059842629980419932336124227260905852728001396283092181164289 (-105077824348063332455363/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0621_4 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3901920313356345199506066355203220902872931555579316022621199066778139834022106969860371134724178209984697485666299043615302082284396548768900634118479438757831773250516939667691518596364492356891786957259655500254303424681703184882774325464838272 (-52524838280674455686613/11687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0621 : ChartTree 31 5 :=
  .split 2 false
    (.leaf leaf_relativeHlawka330Band2Box0621_0)
    (.split 1 true
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0621_1)
        (.leaf leaf_relativeHlawka330Band2Box0621_2))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0621_3)
        (.leaf leaf_relativeHlawka330Band2Box0621_4)))

private theorem support_relativeHlawka330Band2Box0621 : ∀ j, ((model_relativeHlawka330Band2Box0621.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0621_0_valid : leaf_relativeHlawka330Band2Box0621_0.Valid model_relativeHlawka330Band2Box0621 ((tailRatioRanges (1/4:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0621) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 false false) leaf_relativeHlawka330Band2Box0621_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0621_1_valid : leaf_relativeHlawka330Band2Box0621_1.Valid model_relativeHlawka330Band2Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0621_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0621_2_valid : leaf_relativeHlawka330Band2Box0621_2.Valid model_relativeHlawka330Band2Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0621_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0621_3_valid : leaf_relativeHlawka330Band2Box0621_3.Valid model_relativeHlawka330Band2Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0621_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0621_4_valid : leaf_relativeHlawka330Band2Box0621_4.Valid model_relativeHlawka330Band2Box0621 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0621) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0621_4 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0621 : tree_relativeHlawka330Band2Box0621.Valid model_relativeHlawka330Band2Box0621 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0621_0_valid,⟨⟨leaf_relativeHlawka330Band2Box0621_1_valid,leaf_relativeHlawka330Band2Box0621_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0621_3_valid,leaf_relativeHlawka330Band2Box0621_4_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0621 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0621.orders model_relativeHlawka330Band2Box0621.signs := by
    simpa only [model_relativeHlawka330Band2Box0621,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0621.orders model_relativeHlawka330Band2Box0621.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0621.orders model_relativeHlawka330Band2Box0621.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0621.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0620_0_valid
    · exact cap_relativeHlawka330Band2Box0620_1_valid
    · exact cap_relativeHlawka330Band2Box0620_3_valid
    · exact cap_relativeHlawka330Band2Box0620_2_valid
    · exact cap_relativeHlawka330Band2Box0620_7_valid
  have hExtra : model_relativeHlawka330Band2Box0621.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0621.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0621,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0621.signs i (model_relativeHlawka330Band2Box0621.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0621 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0621,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0621 valid_relativeHlawka330Band2Box0621
private def cap_relativeHlawka330Band2Box0622_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000001649/5000000000000:ℚ),(182959/100000000:ℚ),(182959/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0622_3_valid : cap_relativeHlawka330Band2Box0622_3.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0622_3) (p:=(55/16:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0622_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4989932107899/5000000000000:ℚ),(896911/50000000:ℚ),(6753/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0622_4_valid : cap_relativeHlawka330Band2Box0622_4.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0622_4) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0622_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978001707703/10000000000000:ℚ),(179373/10000000:ℚ),(6639/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0622_5_valid : cap_relativeHlawka330Band2Box0622_5.Valid (55/16 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0622_5) (p:=(55/16:ℚ)) (caps:=![⟨(1965930581/2500000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(1965930581/2500000000000:ℚ),(1965930581/2500000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(725834421/10000000000000:ℚ)⟩,⟨(17039183323/2000000000000:ℚ),(1965930581/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0622 : ChartReplay 128 75 11 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 2548276076059403681429679530806395597504654909655637272511882401095150682935471558824519582558835270189459260746471759881748223656869543788706261362787916563647360391124176384646975682960605849745929846887349780200222086526652053135134905879277770637139072557062424132165957770153810230661624850741718015531873161786328899148253010198006756538848899147126630510477353375126006715262285731943834076319551402115100559233115318582217665431011388020397385736758414111166038001459375182522836289828239670896731108462963489624390375338002716297520857581237114911777514037951871085906804707942796408598978478047655588711199780831547589283344701228950208896668802046507545476598374505029981080019726151354659587867258694541701271888405968373525780083258000049020572133792847602077970083166678032419597019556729209977529361457902911728855101729632570136446224106066732448458009056428498518464522274516630286526721317519380840120429093424988825220632621514303228450462746433462676401127049377114756734537588803567728199090485298740857526745900633638908253175682156416291574042051135678237795431335380444462442280016278909098100063303875590865512766933308202514999855638842704077373367204931819339265118799046901262932215409164295286005024670702044929965033012309161372662420117618209063339836364033695322062967194606298025370873737246093248819645691966563312752851532954894124926873379395183382482462851963302444042084191560639958812195025166582477002129620493814243358759154121888647507742553747654958919691021700277194092504984007806554933590457192017535183726943445080445670667384272004515600745369546466664087418716784458626582573873367955834260751619878957605714521090097771451275086657886103743450585203787066635151310953997818020804238657523380883881619372632779198192477260678187459097314398256179350939387382299083711427911363302791004568881949608466829567343614638865779222849473373572505046093605293717804206021708949927389061367099825025540 j.val
  caps := ![cap_relativeHlawka330Band2Box0620_1,cap_relativeHlawka330Band2Box0620_0,cap_relativeHlawka330Band2Box0620_4,cap_relativeHlawka330Band2Box0622_3,cap_relativeHlawka330Band2Box0622_4,cap_relativeHlawka330Band2Box0622_5,cap_relativeHlawka330Band2Box0620_6,cap_relativeHlawka330Band2Box0620_5,cap_relativeHlawka330Band2Box0620_2,cap_relativeHlawka330Band2Box0620_3,cap_relativeHlawka330Band2Box0620_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0622_0 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903066769040967389310244995252058832878563116233338885534017583753614795514327905892724267845711507971606560299678331827708357260496313508509173911882321822123553490303849365154500865024993252083559815169034128124067051266720870859795890511466625 (-2101610849119338180861/467500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_1 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903662827018631539053830783361403997397183972956471537959736056583139092465126900103820574208554521030510236410645942669856187284760495592434672575605793534196273084487267037339287421728521519001761781413088112073331786978160391185174092794274050 (-210193178143839954540483/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_2 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903481852939413580427067898845858321050212893827815355943453365655017953662599292573893861721948002964251123037098825338782075506900611191874167090005737938262091402414577717574337283829294939374819186041758915008058386747265019318366935466320003 (-210183434053751015977983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_3 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903705543986091459790645871181412641271347577543384140064252848616175325558599857686556845899082442045441829799037129035958596117451375217817677539386297265045982256037018232619262881157985009146882436796628768753924959427157246885050841656959237 (-210195476804609879232117/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_4 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3897495382512982485457847426765789659663610062343132126470546719980857308318956047438488990473440626160220960008283335090127925753710646373601145126347414645221207906719968400588214343547541227860130226732415363804624624728890725487039648223437058 (-209861093095914513071253/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_5 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3902445185070552127209753982865923242528221855483441499958994674331079114579643969747415100529033748868580990800536048441587358462738131485940400881010796335490364168376078518804132505075545693986076432321913123121918771866286419045146729641365634 (-210127614882213682927983/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_6 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903140299528248182235036643325688113603823222224806378339448710499812660711878867949859722978556826269960627362107651067176945944331055028228192844874391006816691659015893247146671345611093295251741329694958606689459932536268826313873342191059074 (-210165044331783637894617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_7 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3901556880522822156972795488739937345114233607924307453722553158605057721800500152786222347956031554447996264608779354824182428443041569093017502712914273872242921951603112664795878361940257042699739339821392732985571077565305284320354731577286920 (-105039891997145755558659/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_8 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3901650701569646659376380580302943525320624503043445560006833067677530820205946202779835721575798060307393791780069340740198401581085859431952926929770187773383190206576633510806046277124323895795417777800183181468423877675570373691938904590491906 (-210084835980901803994617/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_9 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3902655748463815192135452082473099223099716812529018990131092815473250320539028201823936918255938735019227224699044895886203989596191285021637775427819085572148992755506403558737471123750409562640428620211558433154211005431566803595976042350092546 (-105069476209165197530001/23375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_10 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3903156031874800675065585413175889452043429035484889230857623904743505423699405933821532960667201022128698306259839102249742552869647512001012392727230726200570912471454339462585780032790809705393625021084116627845880835893585664398808107913875586 (-210165890764496659917843/46750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0622_11 : ReplayLeaf 75 11 := (decodeReplayLeaf 16 3902459693211329703329107533242531811702702906074877977069660227026410703465617900556470624599187059072876916410887719343044947137778342003045193448771562547702670024105075233900577606957391040328765128373312070765152352767718480751063862485688584 (-52532098941629820330363/11687500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0622 : ChartTree 75 11 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0622_0)
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0622_1)
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band2Box0622_2)
                (.leaf leaf_relativeHlawka330Band2Box0622_3))
              (.leaf leaf_relativeHlawka330Band2Box0622_4)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0622_5)
            (.leaf leaf_relativeHlawka330Band2Box0622_6)))
        (.leaf leaf_relativeHlawka330Band2Box0622_7))
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0622_8)
            (.leaf leaf_relativeHlawka330Band2Box0622_9))
          (.leaf leaf_relativeHlawka330Band2Box0622_10))
        (.leaf leaf_relativeHlawka330Band2Box0622_11)))

private def supportIndex_relativeHlawka330Band2Box0622 {n : ℕ} (start : ℕ) (h : start+n≤75)
    (j : Fin n) : Fin 75 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0622_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0622.support (supportIndex_relativeHlawka330Band2Box0622 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0622_through75 : ∀ j : Fin 11, ((model_relativeHlawka330Band2Box0622.support (supportIndex_relativeHlawka330Band2Box0622 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0622 : ∀ j, ((model_relativeHlawka330Band2Box0622.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0622 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0622_through64 a
    rwa [hEq] at hValid
  by_cases ht75 : j.val<75
  · let a : Fin 11 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0622 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0622_through75 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0622_0_valid : leaf_relativeHlawka330Band2Box0622_0.Valid model_relativeHlawka330Band2Box0622 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0622_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_1_valid : leaf_relativeHlawka330Band2Box0622_1.Valid model_relativeHlawka330Band2Box0622 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0622_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_2_valid : leaf_relativeHlawka330Band2Box0622_2.Valid model_relativeHlawka330Band2Box0622 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0622_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_3_valid : leaf_relativeHlawka330Band2Box0622_3.Valid model_relativeHlawka330Band2Box0622 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0622_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_4_valid : leaf_relativeHlawka330Band2Box0622_4.Valid model_relativeHlawka330Band2Box0622 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0622_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_5_valid : leaf_relativeHlawka330Band2Box0622_5.Valid model_relativeHlawka330Band2Box0622 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0622_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_6_valid : leaf_relativeHlawka330Band2Box0622_6.Valid model_relativeHlawka330Band2Box0622 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0622_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_7_valid : leaf_relativeHlawka330Band2Box0622_7.Valid model_relativeHlawka330Band2Box0622 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0622_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_8_valid : leaf_relativeHlawka330Band2Box0622_8.Valid model_relativeHlawka330Band2Box0622 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0622_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_9_valid : leaf_relativeHlawka330Band2Box0622_9.Valid model_relativeHlawka330Band2Box0622 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0622_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_10_valid : leaf_relativeHlawka330Band2Box0622_10.Valid model_relativeHlawka330Band2Box0622 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0622_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0622_11_valid : leaf_relativeHlawka330Band2Box0622_11.Valid model_relativeHlawka330Band2Box0622 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0622) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0622_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0622 : tree_relativeHlawka330Band2Box0622.Valid model_relativeHlawka330Band2Box0622 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0622_0_valid,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0622_1_valid,⟨⟨leaf_relativeHlawka330Band2Box0622_2_valid,leaf_relativeHlawka330Band2Box0622_3_valid⟩,leaf_relativeHlawka330Band2Box0622_4_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0622_5_valid,leaf_relativeHlawka330Band2Box0622_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0622_7_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0622_8_valid,leaf_relativeHlawka330Band2Box0622_9_valid⟩,leaf_relativeHlawka330Band2Box0622_10_valid⟩,leaf_relativeHlawka330Band2Box0622_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0622 (p : ℝ) (hpa : (55/16 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0622.orders model_relativeHlawka330Band2Box0622.signs := by
    simpa only [model_relativeHlawka330Band2Box0622,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0622.orders model_relativeHlawka330Band2Box0622.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0622.orders model_relativeHlawka330Band2Box0622.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0622.caps j).Valid (55/16 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0620_1_valid
    · exact cap_relativeHlawka330Band2Box0620_0_valid
    · exact cap_relativeHlawka330Band2Box0620_4_valid
    · exact cap_relativeHlawka330Band2Box0622_3_valid
    · exact cap_relativeHlawka330Band2Box0622_4_valid
    · exact cap_relativeHlawka330Band2Box0622_5_valid
    · exact cap_relativeHlawka330Band2Box0620_6_valid
    · exact cap_relativeHlawka330Band2Box0620_5_valid
    · exact cap_relativeHlawka330Band2Box0620_2_valid
    · exact cap_relativeHlawka330Band2Box0620_3_valid
    · exact cap_relativeHlawka330Band2Box0620_7_valid
  have hExtra : model_relativeHlawka330Band2Box0622.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0622.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0622,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0622.signs i (model_relativeHlawka330Band2Box0622.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0622 p (55/16 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0622,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0622 valid_relativeHlawka330Band2Box0622
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (55/16 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 3 → Prop := ![((-41/50 : ℝ)*X 0 0 + (-7/80 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2336333/1870000 : ℝ) (397812093/187000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0620 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0621 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0622 p ha hb X h he ht

#print axioms solution

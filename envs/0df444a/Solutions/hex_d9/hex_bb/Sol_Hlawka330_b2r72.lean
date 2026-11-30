-- Prove2me | solution 1 for Hlawka330.b2r72
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:34:29.318136+00:00
-- url     : https://prove2.me/submissions/9dd232ed-e9be-4781-be95-e093e256bd2f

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (551/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1114816562131/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1528103996739/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6114816562131/5000000000000 : ℝ) ^ (551/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6114816562131/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(551/160:ℚ)) ⟨6114816562131, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13757737121001/10000000000000 : ℝ) ^ (551/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13757737121001/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(551/160:ℚ)) ⟨13757737121001, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (551/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(117236753/93670000:ℚ),(19891162113/9367000000:ℚ),(361943/500000:ℚ),(1114816562131/5000000000000:ℚ),(1528103996739/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0720_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(978109/100000000:ℚ),(978109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_0_valid : cap_relativeHlawka330Band2Box0720_0.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_0) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(978109/100000000:ℚ),(18027/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_1_valid : cap_relativeHlawka330Band2Box0720_1.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_1) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18027/10000000:ℚ),(978109/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_2_valid : cap_relativeHlawka330Band2Box0720_2.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_2) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4990027010417/5000000000000:ℚ),(977573/100000000:ℚ),(443987/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_3_valid : cap_relativeHlawka330Band2Box0720_3.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_3) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18027/10000000:ℚ),(18027/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_4_valid : cap_relativeHlawka330Band2Box0720_4.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_4) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9980054026771/10000000000000:ℚ),(443987/25000000:ℚ),(18017/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_5_valid : cap_relativeHlawka330Band2Box0720_5.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_5) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9980054026771/10000000000000:ℚ),(18017/10000000:ℚ),(443987/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_6_valid : cap_relativeHlawka330Band2Box0720_6.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_6) (p:=(551/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(4990027010417/5000000000000:ℚ),(443987/25000000:ℚ),(53/160000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_7_valid : cap_relativeHlawka330Band2Box0720_7.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_7) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(35668251/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_8 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9988566714271/10000000000000:ℚ),(1094933/100000000:ℚ),(18017/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_8_valid : cap_relativeHlawka330Band2Box0720_8.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_8) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_9 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9986729339271/10000000000000:ℚ),(1094877/100000000:ℚ),(20451/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_9_valid : cap_relativeHlawka330Band2Box0720_9.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_9) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_10 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2490298991167/2500000000000:ℚ),(2456839/100000000:ℚ),(32667/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_10_valid : cap_relativeHlawka330Band2Box0720_10.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_10) (p:=(551/160:ℚ)) (caps:=![⟨(490024909/156250000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_11 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9963028643321/10000000000000:ℚ),(2456963/100000000:ℚ),(17987/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_11_valid : cap_relativeHlawka330Band2Box0720_11.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_11) (p:=(551/160:ℚ)) (caps:=![⟨(490024909/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(490024909/156250000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_12 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9978217076771/10000000000000:ℚ),(887929/50000000:ℚ),(20451/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_12_valid : cap_relativeHlawka330Band2Box0720_12.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_12) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(35668251/500000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_13 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9960131126771/10000000000000:ℚ),(70999/4000000:ℚ),(70999/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_13_valid : cap_relativeHlawka330Band2Box0720_13.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_13) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(7762182641/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0720_14 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990027010417/5000000000000:ℚ),(443987/25000000:ℚ),(977573/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0720_14_valid : cap_relativeHlawka330Band2Box0720_14.Valid (551/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0720_14) (p:=(551/160:ℚ)) (caps:=![⟨(7762182641/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7762182641/10000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(42230469447/5000000000000:ℚ),(42230469447/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0720 : ChartReplay 128 116 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 323931524870341007831448132916298465660195604292839417849639273034592400924835317957104816760859139771491797291037686265136774556606069199385118570465146105863299265362158227362184429375796221127645192594473683073166578996763103627572986117062339168609603565550524869109736755021673914732535522862454315842348326891677895801726984922116338612045662402723164683001563173331766560446974297571374471085533983512857891985434282205902463316950346555214759852669617871483940999831320478354834160953146548130331691226069442691470793842548121567011026506804306435709520529359882813028204302550506485157582716719290111316010078013202224520480607447225533551249652705655616878858419092715427595358559996418730619083477089006169019965968350012212368702470498067523405090039849960698345951784255685013599993481597062465472572338927726537364873381985973102508784059266532197355809418408864553681703388168333536268492291829862655217218909368964504259516373595967438031442488352758369526345500332487288358478417246059294705084852048710900572742859866210624049657763044027540855743883301198112503374621906041465400271602677492114060453614201770233016819984095214542236100417996155301650743510893944668603654828762488124019774905330130117883574907037624949259038720678660372811099532756483783781674786081758485115526885739941651796233040128664264281633430445805525357084584110196282030930793579967058025818660057835624334741366504293989074605654658457677434605889441797662215429605277585819379006163357854495382353778623254883983861593247648783156826727419378938117054040003753924923300415986110988297347128420270262461358720131507659074062094962463923995009634838781294973230691902569973239223151043516471481222757792201556429327595352119409865715969275628513783363876508897835417828889003527095518008512229024973598390314768562109750933564398033767481867399976390347644849913972522252816824593235983021335313811235625023083161869973639081535751536247538393149138350701541132505397676664720278441164008120255663649365429504447980469738474638420690976807690979098836394703381804972704366069479398462246117986367230833121308385284781994980976501656634581299256161743760607094064950581926449404602351734694802561241179182359374506314427445884348240634766636237986443759188385462768593933410657234681965449354932352603075341188177954878854117696562439033135883145222554551413969759002385431887184218525084002124135684253633192901155905511977482341146062868715915228996982573304933258118198587144033820294351523889807191155859826462570296007827201871681351063722519885728427000503167959559234663972235824832740558776858027597208018739142202341009100899801008077575395818068222677779098542636077643445779926806911538594522224094118558805734300389935886463263476699031347431331753382342038810499859731205373856357301489810451428796139927515901276644375208169143587133527369989189924967183251910774478012919358945221121408699627992288927321075720685350766841137907698711855582666491102286696162232068990612052417279456162649908 j.val
  caps := ![cap_relativeHlawka330Band2Box0720_0,cap_relativeHlawka330Band2Box0720_1,cap_relativeHlawka330Band2Box0720_2,cap_relativeHlawka330Band2Box0720_3,cap_relativeHlawka330Band2Box0720_4,cap_relativeHlawka330Band2Box0720_5,cap_relativeHlawka330Band2Box0720_6,cap_relativeHlawka330Band2Box0720_7,cap_relativeHlawka330Band2Box0720_8,cap_relativeHlawka330Band2Box0720_9,cap_relativeHlawka330Band2Box0720_10,cap_relativeHlawka330Band2Box0720_11,cap_relativeHlawka330Band2Box0720_12,cap_relativeHlawka330Band2Box0720_13,cap_relativeHlawka330Band2Box0720_14]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0720_0 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914338891158161660737768278928295327060065073101334594504956446271529973405441360347629178229116377065016602661370978168703418398654310905873588944456718193608557598634657728617724871133923168778367867122530561015594175960682529280018306484056320 (-21115124445305113812764761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_1 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3911685672587160253495254413952776445608036614755626885309959639742263683799819178283701620576649605129099242140958787513418935489406385654901298219925575148627527610581067802150428058675401208667510497360823812190421710706125478050246849937977600 (-10550406097507297629884663/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_2 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3915103420687981667446952542279221021263176249205183183163034884365094260432738807950096664421428593109546966325092199571603625037368649856757837595938698154950006622305599764352946704669757568334183975103326235137934858765495014723055474670481668 (-21119248774483708904266731/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_3 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3910649369375337947709117136872770460075336704429446388664622160263298373676998472921248085921977114474191733407093150436923066769703858550424058308618919356931365920702320351915046993659815594834510158738271393699368272270357216156150535093084290 (-21095222029433071086268701/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_4 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3915326408467512618915209276453282025706035103788892539794648694592630500239487557527969698840785728805328187405306750862552722099194502098747844053053784036161583078878535587905514118459487469578931535051383257197692506239075961495506343532605700 (-21120451689210897410266731/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_5 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914925806662912097576555974468071033716048344649099309403119545451702062925988893930680777607997507627764602508430830130323607686417949991205462619573181022331831134070710135162249140700305978974059309615793720464372670318067163121910208597242116 (-2111829082383609677428947/468350000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_6 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3913861919750759985764448167521246264801234016240461488005908818945173952078158599573078693703180605959592818045522634408446042893862509942533929319455601842116280363975171428725860386699215059962445959613146583203926368228572142722786855082438916 (-21112551583083694011629109/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_7 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914675886356336437240739721393809392290551167187537563659159893669319333073970113196807872941930732610833165500911459297271971180737112061516208671073724869534528470594915165650632110467470037542657941300624769390463693643804140826837242936471812 (-21116942288125161159120211/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_8 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3911507589717325711696463532396843669967405391279550982598596181980182711143083276687246227965162103354965919606623361296100635755281064242762718933255940665806693390425565262054994367221504917300807018681105687731528055375184227400706256564678786 (-21099851349037611408650193/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_9 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914572818648871437670292804819803795193159532103905529847245755952832086804528896257093626933338074580182948899522579296459548305056828596303844491653647160182053084335914152045545148435793581920573827895632204089296601545543503092908534317887746 (-21116386503142322132333269/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_10 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3915069846193435372931931157866798943326008341102900285872499058626897226630965889330775580251044355605995938139308987202367884621981991336664273146192358624820158102923375146747381602180590588459798096653741117769402538462409925293342728279208194 (-5279766930547889373970373/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_11 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914910438973398792848936257829309930976997741227094940870514216615162276553818662546391143856402556747128027334534990293688797732352831656764923815960758730286562639149269858952764354662803638656043276546673808566785656401812095970062864462409856 (-4223641457415108451830519/936700000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_12 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3913607753794369220740520168572201805366218585223861100499340061232081648750549442218654009617427472067614658977102363333339923718666090920978304349480133903787123495228932109882379936457055751343922838668977285366476589990974464822959521939845248 (-5277795080622631051395373/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_13 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914262755977743162104017219652345711116823415280158700447465995360703261351557651317071382621919771452659320801681848798734721150227514335906019017872370454527138259547649794050608135094023246000591026738647120988659358631642124243408488087859458 (-21114713755430228558798223/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_14 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3914766920381503688231522940672109046250818757981381338939377892540193108313892927318413506975092258615057799229433109180793820740375651851329795208596299149825820234201415967039933205453920023063483615206206700579226035272336433107891690564923650 (-21117433482157728480016731/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_15 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3915306638846596489477333152387877360558907627379658162303527633082447733196262480622644650090613967915080583592777701609842275199358668255474311661937588375394636879265294774408577633067729891312682622575722828775300246077834024054096483336237314 (-10560172421725570743890337/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0720_16 : ReplayLeaf 116 15 := (decodeReplayLeaf 16 3915311301247313094861964193494902233972017737663001794860418396782354665560255941483858419285088715094765188695862745016008413433015458248357262370878933012977401178932120348449066443732190680667315852390329090062409035116189737486177581119115392 (-211203701742583584591/46835000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0720 : ChartTree 116 15 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0720_0)
      (.leaf leaf_relativeHlawka330Band2Box0720_1))
    (.split 1 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band2Box0720_2)
              (.leaf leaf_relativeHlawka330Band2Box0720_3))
            (.split 0 true
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0720_4)
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka330Band2Box0720_5)
                    (.leaf leaf_relativeHlawka330Band2Box0720_6))
                  (.leaf leaf_relativeHlawka330Band2Box0720_7)))
              (.leaf leaf_relativeHlawka330Band2Box0720_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0720_9)
            (.leaf leaf_relativeHlawka330Band2Box0720_10)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band2Box0720_11)
          (.leaf leaf_relativeHlawka330Band2Box0720_12)))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0720_13)
            (.leaf leaf_relativeHlawka330Band2Box0720_14))
          (.leaf leaf_relativeHlawka330Band2Box0720_15))
        (.leaf leaf_relativeHlawka330Band2Box0720_16)))

private def supportIndex_relativeHlawka330Band2Box0720 {n : ℕ} (start : ℕ) (h : start+n≤116)
    (j : Fin n) : Fin 116 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0720_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0720.support (supportIndex_relativeHlawka330Band2Box0720 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0720_through116 : ∀ j : Fin 52, ((model_relativeHlawka330Band2Box0720.support (supportIndex_relativeHlawka330Band2Box0720 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0720 : ∀ j, ((model_relativeHlawka330Band2Box0720.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0720 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0720_through64 a
    rwa [hEq] at hValid
  by_cases ht116 : j.val<116
  · let a : Fin 52 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0720 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0720_through116 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0720_0_valid : leaf_relativeHlawka330Band2Box0720_0.Valid model_relativeHlawka330Band2Box0720 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0720_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_1_valid : leaf_relativeHlawka330Band2Box0720_1.Valid model_relativeHlawka330Band2Box0720 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0720_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_2_valid : leaf_relativeHlawka330Band2Box0720_2.Valid model_relativeHlawka330Band2Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0720_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_3_valid : leaf_relativeHlawka330Band2Box0720_3.Valid model_relativeHlawka330Band2Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0720_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_4_valid : leaf_relativeHlawka330Band2Box0720_4.Valid model_relativeHlawka330Band2Box0720 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band2Box0720_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_5_valid : leaf_relativeHlawka330Band2Box0720_5.Valid model_relativeHlawka330Band2Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0720_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_6_valid : leaf_relativeHlawka330Band2Box0720_6.Valid model_relativeHlawka330Band2Box0720 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0720_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_7_valid : leaf_relativeHlawka330Band2Box0720_7.Valid model_relativeHlawka330Band2Box0720 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0720_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_8_valid : leaf_relativeHlawka330Band2Box0720_8.Valid model_relativeHlawka330Band2Box0720 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0720_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_9_valid : leaf_relativeHlawka330Band2Box0720_9.Valid model_relativeHlawka330Band2Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0720_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_10_valid : leaf_relativeHlawka330Band2Box0720_10.Valid model_relativeHlawka330Band2Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0720_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_11_valid : leaf_relativeHlawka330Band2Box0720_11.Valid model_relativeHlawka330Band2Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band2Box0720_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_12_valid : leaf_relativeHlawka330Band2Box0720_12.Valid model_relativeHlawka330Band2Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0720_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_13_valid : leaf_relativeHlawka330Band2Box0720_13.Valid model_relativeHlawka330Band2Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0720_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_14_valid : leaf_relativeHlawka330Band2Box0720_14.Valid model_relativeHlawka330Band2Box0720 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0720_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_15_valid : leaf_relativeHlawka330Band2Box0720_15.Valid model_relativeHlawka330Band2Box0720 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0720_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0720_16_valid : leaf_relativeHlawka330Band2Box0720_16.Valid model_relativeHlawka330Band2Box0720 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0720) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0720_16 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0720 : tree_relativeHlawka330Band2Box0720.Valid model_relativeHlawka330Band2Box0720 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0720_0_valid,leaf_relativeHlawka330Band2Box0720_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0720_2_valid,leaf_relativeHlawka330Band2Box0720_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0720_4_valid,⟨⟨leaf_relativeHlawka330Band2Box0720_5_valid,leaf_relativeHlawka330Band2Box0720_6_valid⟩,leaf_relativeHlawka330Band2Box0720_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0720_8_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0720_9_valid,leaf_relativeHlawka330Band2Box0720_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0720_11_valid,leaf_relativeHlawka330Band2Box0720_12_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0720_13_valid,leaf_relativeHlawka330Band2Box0720_14_valid⟩,leaf_relativeHlawka330Band2Box0720_15_valid⟩,leaf_relativeHlawka330Band2Box0720_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0720 (p : ℝ) (hpa : (551/160 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0720.orders model_relativeHlawka330Band2Box0720.signs := by
    simpa only [model_relativeHlawka330Band2Box0720,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0720.orders model_relativeHlawka330Band2Box0720.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0720.orders model_relativeHlawka330Band2Box0720.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0720.caps j).Valid (551/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0720_0_valid
    · exact cap_relativeHlawka330Band2Box0720_1_valid
    · exact cap_relativeHlawka330Band2Box0720_2_valid
    · exact cap_relativeHlawka330Band2Box0720_3_valid
    · exact cap_relativeHlawka330Band2Box0720_4_valid
    · exact cap_relativeHlawka330Band2Box0720_5_valid
    · exact cap_relativeHlawka330Band2Box0720_6_valid
    · exact cap_relativeHlawka330Band2Box0720_7_valid
    · exact cap_relativeHlawka330Band2Box0720_8_valid
    · exact cap_relativeHlawka330Band2Box0720_9_valid
    · exact cap_relativeHlawka330Band2Box0720_10_valid
    · exact cap_relativeHlawka330Band2Box0720_11_valid
    · exact cap_relativeHlawka330Band2Box0720_12_valid
    · exact cap_relativeHlawka330Band2Box0720_13_valid
    · exact cap_relativeHlawka330Band2Box0720_14_valid
  have hExtra : model_relativeHlawka330Band2Box0720.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0720.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0720,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0720.signs i (model_relativeHlawka330Band2Box0720.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0720 p (551/160 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0720,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0720 valid_relativeHlawka330Band2Box0720
private def model_relativeHlawka330Band2Box0721 : ChartReplay 128 96 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 11671440813905938091610161081841005634321386634711380812689588804557385391824555682398115643580336587934266273221511923599902636695275002220991877448051351177263912813552475508403019429758590578484079477331872421703156479446711894696348450634238375206816733962353260684032684693544956912948164730193456481632405568862199121391239586248381453896148050962727320593438139786797149080773410395663310678631900145215805364967473163880471265883376435930745800821336655840350046433387598254027428843685722520766200326516184785822103844431543156379758212909652387130743006484738389503363132922002217566903628313531917564071800715354601046949775047736205592404642934507053084046327385889545915386531135246543300190248976212566003690038824136681216083578931862280524803392815953832850059283205576917318207054090246217695428593110361354616898518663299466337273441585440971716870218878251589911608778953015462466484798941396141283549730132486465143884219689182335893705923263303672530274637203948353387260310199959643154774896622277495576564313315815587530543671538152948426961318522985793660941777336973951280000062959871727709457967198261324630287160539842897216507645065895226680496878802040404938034724164432246177086977864434623601207084901707101966834983361636643241420634039326249266812581218504260275276227273326760517785698477600160005962505342492332152410005524646037325456659199906489610671211097713722402482910681238839691021651642741372974127980426042208631378619929812993114352856702379578822174777522635566803792577840873501377467668760388635855223213182637261958351855396270642836577223373878752266694499533456684932643240620279200054100943459533622173223783448166451896831285708677108167491825931529277482904135744531404883775853714389577469508863698430992996632713722982424329307054491006070248556100507482298577037637498939630806588359001100373600725108093045329261871903077952765158893751880116085166379116833088303273112760328511242890309191845648218177901585269236640258703746338220874097565880859000812924165113200294888019022771756118999690014694389537230639495342256093127478496291202755288100602103043983354203870382255139577729571266149234062756981139994226412888019816266082809591386846358448912269224712516998391216107243849378815682171598930539247056055991867579906500975689365344295337548809779853414444367915747701299706020670655500385460333058806512156540917366458075082356786041273380085486074762982961345654809663858112729429942504528459521303768731032028652303924 j.val
  caps := ![cap_relativeHlawka330Band2Box0720_2,cap_relativeHlawka330Band2Box0720_4,cap_relativeHlawka330Band2Box0720_5,cap_relativeHlawka330Band2Box0720_1,cap_relativeHlawka330Band2Box0720_3,cap_relativeHlawka330Band2Box0720_0,cap_relativeHlawka330Band2Box0720_13,cap_relativeHlawka330Band2Box0720_14]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0721_0 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914287708938003240525644785604048059292492562274423443498644366084391805574288703825419957910011308203121407156867502908096418776746943027632918476085398887200816194178885353453955227675170775050338254233955148169199749934373753417875614985515137 (-21114848550005709368614761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_1 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914394553450518207003278508616664181028484141432039472384974317910874313460895705237790110897708153064359004190280472706720406500360430548870614603334270667363525001956187272462193061366332825924189261404074536703306919216558830052424873126674561 (-422308494455829674493/93670000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_2 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914469412331299022402057194663668026349127674875745875203505844871590062626560422034975264815593939648520129781688492035794025623114755352498405850454548655512217018091384287293078846811155946801085990639601217649507394722392538162658680614760577 (-10557914219434415616439761/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_3 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914599933504436424447450350084747122162534514870645955288491979657476687905346378209555136166190261278390595920839817958326435557961161321923498001772009245023157870666266654028351360733755949019133374018825817219122178242616769795087089505984641 (-5279133173474144702345373/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_4 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3901475900613166072782917572874310192052859717497166419011276242641407569514118549406039382242477443928172105198115797991395093748608863874130143348208741121514838979372419249136555711679609153883061199361004884355495589161299009555042227744952449 (-21045737437491033481735239/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_5 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3915177315832303021392247337135549905765504444643165574960921221334294143539248511994105099172429352398430769258799132565106182568760876172444212136321204525370896997734417993375709006024567839049702898467072185921176172708146392242540576207724673 (-10559823594003624006964761/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_6 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914332691988493717769011897788253123824559120959145429228597065414115871795227680864139019175290591238939313214431309929274948291820661959009389748497585480440030689611571227594548702188041304695837015868086137112734956490251616769345721222348931 (-21115091485902204733114761/4683500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_7 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3914531377981048649106809785785997631400314662330624806981876861544018105041570820573113100903541039365886575498643680566492581795273359278076358092892844913961396631377511041078570293585591365459206157588998195417685220501673685938705252489625731 (-5279040724138991899557873/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_8 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3915086177619409092924615844075758887090437355875737942953275187425640516059703523878561366018078562743618675922613338346052635135375948098187740830151551519090250869488836186666842433652804094730417711791465384241213291304288283072390774866489606 (-5279788852033187279907873/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_9 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3913576653758303159632976331901007366234138242616497689474264160992174428883941978886005873781113969442621348809011741113996858073952763761012799350031010249592296841821308358510274098821897232510818325472585279871588663839856097351353596561240326 (-5277753179426337579207873/1170875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_10 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3913884815003442201112674994740859531477839208748476316493016631529070375549589915878846962965492290431625142434046608922713965097516612673228339234488537775995400186586967789214522199253854468379330411562200717716795223167841521119336046278652166 (-10556337707558973983791731/2341750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_11 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3915140120814294511349178925773720088792733418132744590609095522221975631794195536732861152391468331293363653488492519412007884890794478934125494276898701862656558420512762917488148590941039958908030391701612528991434475527503735999204118025122055 (-422388933791478984867/93670000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0721_12 : ReplayLeaf 96 8 := (decodeReplayLeaf 16 3908015477627418619040268340269445249032124047354592502607376793928325170611208869177735734575969129086977331533726439235436003937031045217646802425959058919287395508827085940797063607085859701205051167727733959884272278366661262562538693576012039 (-4216202820132129178749087/936700000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0721 : ChartTree 96 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0721_0)
            (.leaf leaf_relativeHlawka330Band2Box0721_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0721_2)
            (.leaf leaf_relativeHlawka330Band2Box0721_3)))
        (.leaf leaf_relativeHlawka330Band2Box0721_4))
      (.leaf leaf_relativeHlawka330Band2Box0721_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0721_6)
            (.leaf leaf_relativeHlawka330Band2Box0721_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0721_8)
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0721_9)
              (.leaf leaf_relativeHlawka330Band2Box0721_10))))
        (.leaf leaf_relativeHlawka330Band2Box0721_11))
      (.leaf leaf_relativeHlawka330Band2Box0721_12))

private def supportIndex_relativeHlawka330Band2Box0721 {n : ℕ} (start : ℕ) (h : start+n≤96)
    (j : Fin n) : Fin 96 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0721_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0721.support (supportIndex_relativeHlawka330Band2Box0721 0 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0721_through96 : ∀ j : Fin 32, ((model_relativeHlawka330Band2Box0721.support (supportIndex_relativeHlawka330Band2Box0721 64 (by decide) j)).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0721 : ∀ j, ((model_relativeHlawka330Band2Box0721.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0721 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0721_through64 a
    rwa [hEq] at hValid
  by_cases ht96 : j.val<96
  · let a : Fin 32 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0721 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0721_through96 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0721_0_valid : leaf_relativeHlawka330Band2Box0721_0.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0721_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_1_valid : leaf_relativeHlawka330Band2Box0721_1.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0721_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_2_valid : leaf_relativeHlawka330Band2Box0721_2.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0721_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_3_valid : leaf_relativeHlawka330Band2Box0721_3.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0721_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_4_valid : leaf_relativeHlawka330Band2Box0721_4.Valid model_relativeHlawka330Band2Box0721 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0721_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_5_valid : leaf_relativeHlawka330Band2Box0721_5.Valid model_relativeHlawka330Band2Box0721 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0721_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_6_valid : leaf_relativeHlawka330Band2Box0721_6.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0721_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_7_valid : leaf_relativeHlawka330Band2Box0721_7.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0721_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_8_valid : leaf_relativeHlawka330Band2Box0721_8.Valid model_relativeHlawka330Band2Box0721 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0721_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_9_valid : leaf_relativeHlawka330Band2Box0721_9.Valid model_relativeHlawka330Band2Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0721_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_10_valid : leaf_relativeHlawka330Band2Box0721_10.Valid model_relativeHlawka330Band2Box0721 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0721_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_11_valid : leaf_relativeHlawka330Band2Box0721_11.Valid model_relativeHlawka330Band2Box0721 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0721_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0721_12_valid : leaf_relativeHlawka330Band2Box0721_12.Valid model_relativeHlawka330Band2Box0721 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0721) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0721_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0721 : tree_relativeHlawka330Band2Box0721.Valid model_relativeHlawka330Band2Box0721 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0721_0_valid,leaf_relativeHlawka330Band2Box0721_1_valid⟩,⟨leaf_relativeHlawka330Band2Box0721_2_valid,leaf_relativeHlawka330Band2Box0721_3_valid⟩⟩,leaf_relativeHlawka330Band2Box0721_4_valid⟩,leaf_relativeHlawka330Band2Box0721_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0721_6_valid,leaf_relativeHlawka330Band2Box0721_7_valid⟩,⟨leaf_relativeHlawka330Band2Box0721_8_valid,⟨leaf_relativeHlawka330Band2Box0721_9_valid,leaf_relativeHlawka330Band2Box0721_10_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0721_11_valid⟩,leaf_relativeHlawka330Band2Box0721_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0721 (p : ℝ) (hpa : (551/160 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0721.orders model_relativeHlawka330Band2Box0721.signs := by
    simpa only [model_relativeHlawka330Band2Box0721,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0721.orders model_relativeHlawka330Band2Box0721.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0721.orders model_relativeHlawka330Band2Box0721.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0721.caps j).Valid (551/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0720_2_valid
    · exact cap_relativeHlawka330Band2Box0720_4_valid
    · exact cap_relativeHlawka330Band2Box0720_5_valid
    · exact cap_relativeHlawka330Band2Box0720_1_valid
    · exact cap_relativeHlawka330Band2Box0720_3_valid
    · exact cap_relativeHlawka330Band2Box0720_0_valid
    · exact cap_relativeHlawka330Band2Box0720_13_valid
    · exact cap_relativeHlawka330Band2Box0720_14_valid
  have hExtra : model_relativeHlawka330Band2Box0721.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0721.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0721,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0721.signs i (model_relativeHlawka330Band2Box0721.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0721 p (551/160 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0721,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0721 valid_relativeHlawka330Band2Box0721
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (551/160 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]],![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (117236753/93670000 : ℝ) (19891162113/9367000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0720 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0721 p ha hb X h he ht

#print axioms solution

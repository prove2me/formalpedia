-- Prove2me | solution 1 for Hlawka330.b2r52
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:17:21.542252+00:00
-- url     : https://prove2.me/submissions/62a92aed-c15a-4ea4-b92c-ff4a9664706d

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
private def cap_relativeHlawka330Band2Box0520_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(188461/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_0_valid : cap_relativeHlawka330Band2Box0520_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_1_valid : cap_relativeHlawka330Band2Box0520_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_2_valid : cap_relativeHlawka330Band2Box0520_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_2) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_3_valid : cap_relativeHlawka330Band2Box0520_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_3) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_4_valid : cap_relativeHlawka330Band2Box0520_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_4) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_5_valid : cap_relativeHlawka330Band2Box0520_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_5) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_6_valid : cap_relativeHlawka330Band2Box0520_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_6) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_7_valid : cap_relativeHlawka330Band2Box0520_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_7) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0520_8 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0520_8_valid : cap_relativeHlawka330Band2Box0520_8.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0520_8) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0520 : ChartReplay 128 49 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative69d20n128 (by decide) (69/49:ℚ) 99281143149154762212503801142028427031934961694264755756697234686601236991218879098200556642763975390937206119450294149551246950823021387666373009532046541055790659118186278146840723193061519134975163056051841130150153929726908708273901362230913423577794085414629327169436323094178510062483498660756296046203664725780463548152906008705737377128291471492101442814425588481323209337342530150126216563939207042068919833432925148168580463306314741335524326227584572387536857879959364855270493575989792838905657084333275714047948165219477882475791848154683274844577524040482747217382386302345079191365699210137828815736371017308434666488310333589742687787374241549850520068960504858197280855652396617228229827891437733562110504847998583621602621641872477629991579904657404001789513305461761596141308723479229865544459861871162791025139077380492378914613551776642094544123057846504925100574826400278949343277664158388722942397515187060834379715769975152945400329970719651928834093711841447021974634122012779012489887944238411172511874949942229913557369737862255473955085336936237003664147057604134694847930134714589301615492713437728821186409458430089798998975010689264821534175916736564607546900199811462774296201397319627476047969805876989871914733556522875598653905020940 j.val
  caps := ![cap_relativeHlawka330Band2Box0520_0,cap_relativeHlawka330Band2Box0520_1,cap_relativeHlawka330Band2Box0520_2,cap_relativeHlawka330Band2Box0520_3,cap_relativeHlawka330Band2Box0520_4,cap_relativeHlawka330Band2Box0520_5,cap_relativeHlawka330Band2Box0520_6,cap_relativeHlawka330Band2Box0520_7,cap_relativeHlawka330Band2Box0520_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0520_0 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3880450713416766691181803363669718387414970696408220337964104734341520720808090204267039563074874633953721275804756172754033667483778008345689898169828278334617576241656430948672529623025121267509893346657952126703787915774383853415614038933475457 (-104091763172311352364069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_1 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3865370686213632452580437468113222629814034795421985328525463074248334284940367284153471791302417584586658895847415397267772307057426096131506001017802568418392292187604281340813852171100729044702718377500312153093887469691589687909719259112558721 (-51843622838705250164523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_2 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3880401588904186463341761876954414725683075253336980115444196453176875690485087314260164009933752556373609782528145960938182102873722129606218685901361389148692324293167714101888667395699617327250223704587963590458602376811222394413329043172855937 (-52045223216881080614523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_3 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3878706142046901555589472478382166002222307447189849784044920596269682144012384930168808478526781150305817205692902608280113844681354945464636122264240256244967252404212385687466388959482996456436430920871685329003377234070368780906978786610794624 (-104044967370009578898069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_4 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3879808474229768121166785265109467841805111859344791334144391447712006422164530165827399295700382989734649214204917153682898305381538630295401712256576024989465404898783447814210435446537221106923675854825441785670298490299304082954152244086944006 (-104074536635379379771863/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_5 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3871530264546005017731977111992509473166310832726255935928901808152452189193843493154733417746892964172337287070737931761319483315286284177440817676378152936241540212419350608153946384717159446586449552955372758139187188200574543998147043503223046 (-51926237679656932236369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_6 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3874146704849900070346123453468154450717788518051911979238587575477580257385713067083554691680339778719760903278697256422713921655208011712496924762261551252799264829362917892295029830298318947170226763316918843339546446205786560395477850212905219 (-51961329938945076799023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_7 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3877860867029808520312509843026074919163712884245763953641912174583805553084436820709384597080883213502247939238974149510642148554940758615267383862711920582545050808951341222965735616408677700315083955630873731604799379980926484137408043590905984 (-104022292682378863132023/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_8 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3880521404788527422546827110823973935540522823473978349627741400304040703912214418659436319261172610855013125700195220845829734142368838807655736429772539294870023903129548444193550828666304007626541257362246329706362808995578663837435575454511366 (-20818731919350632816343/4658000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0520_9 : ReplayLeaf 49 9 := (decodeReplayLeaf 16 3874414180788225616925450134697316745708371909593990700089365191663518998360732585905245688905056861721676175854184442435514690238440099774025677884540162689337866192747106461564178480882702092492626248322059287853208823968310903016404417435513091 (-103929835846326565371069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0520 : ChartTree 49 9 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.leaf leaf_relativeHlawka330Band2Box0520_0)
        (.leaf leaf_relativeHlawka330Band2Box0520_1))
      (.leaf leaf_relativeHlawka330Band2Box0520_2))
    (.split 1 false
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0520_3)
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band2Box0520_4)
            (.leaf leaf_relativeHlawka330Band2Box0520_5)))
        (.leaf leaf_relativeHlawka330Band2Box0520_6))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0520_7)
          (.leaf leaf_relativeHlawka330Band2Box0520_8))
        (.leaf leaf_relativeHlawka330Band2Box0520_9)))

private theorem support_relativeHlawka330Band2Box0520 : ∀ j, ((model_relativeHlawka330Band2Box0520.support j).witness).Valid supportGridRelative69d20n128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0520_0_valid : leaf_relativeHlawka330Band2Box0520_0.Valid model_relativeHlawka330Band2Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0520_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_1_valid : leaf_relativeHlawka330Band2Box0520_1.Valid model_relativeHlawka330Band2Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0520_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_2_valid : leaf_relativeHlawka330Band2Box0520_2.Valid model_relativeHlawka330Band2Box0520 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0520_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_3_valid : leaf_relativeHlawka330Band2Box0520_3.Valid model_relativeHlawka330Band2Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0520_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_4_valid : leaf_relativeHlawka330Band2Box0520_4.Valid model_relativeHlawka330Band2Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka330Band2Box0520_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_5_valid : leaf_relativeHlawka330Band2Box0520_5.Valid model_relativeHlawka330Band2Box0520 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0520_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_6_valid : leaf_relativeHlawka330Band2Box0520_6.Valid model_relativeHlawka330Band2Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0520_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_7_valid : leaf_relativeHlawka330Band2Box0520_7.Valid model_relativeHlawka330Band2Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0520_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_8_valid : leaf_relativeHlawka330Band2Box0520_8.Valid model_relativeHlawka330Band2Box0520 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0520_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0520_9_valid : leaf_relativeHlawka330Band2Box0520_9.Valid model_relativeHlawka330Band2Box0520 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0520) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0520_9 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0520 : tree_relativeHlawka330Band2Box0520.Valid model_relativeHlawka330Band2Box0520 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band2Box0520_0_valid,leaf_relativeHlawka330Band2Box0520_1_valid⟩,leaf_relativeHlawka330Band2Box0520_2_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0520_3_valid,⟨leaf_relativeHlawka330Band2Box0520_4_valid,leaf_relativeHlawka330Band2Box0520_5_valid⟩⟩,leaf_relativeHlawka330Band2Box0520_6_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0520_7_valid,leaf_relativeHlawka330Band2Box0520_8_valid⟩,leaf_relativeHlawka330Band2Box0520_9_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0520 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0520.orders model_relativeHlawka330Band2Box0520.signs := by
    simpa only [model_relativeHlawka330Band2Box0520,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0520.orders model_relativeHlawka330Band2Box0520.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0520.orders model_relativeHlawka330Band2Box0520.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0520.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0520_0_valid
    · exact cap_relativeHlawka330Band2Box0520_1_valid
    · exact cap_relativeHlawka330Band2Box0520_2_valid
    · exact cap_relativeHlawka330Band2Box0520_3_valid
    · exact cap_relativeHlawka330Band2Box0520_4_valid
    · exact cap_relativeHlawka330Band2Box0520_5_valid
    · exact cap_relativeHlawka330Band2Box0520_6_valid
    · exact cap_relativeHlawka330Band2Box0520_7_valid
    · exact cap_relativeHlawka330Band2Box0520_8_valid
  have hExtra : model_relativeHlawka330Band2Box0520.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0520.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0520,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0520.signs i (model_relativeHlawka330Band2Box0520.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0520 p (137/40 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridRelative69d20n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative69d20n128,support_relativeHlawka330Band2Box0520,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0520 valid_relativeHlawka330Band2Box0520
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(69/20 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0520 p ha hb X h he ht

#print axioms solution

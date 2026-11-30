-- Prove2me | solution 1 for Hlawka330.b3r83
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:06:39.421454+00:00
-- url     : https://prove2.me/submissions/fa347f50-5246-4e60-9314-7e411a2bc211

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

def gridExponentsRelative7d2n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridRelative7d2n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative7d2n64[i.val]!⟩

theorem supportGridValidRelative7d2n64 : supportGridRelative7d2n64.Valid (7/5:ℚ) (7/5:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0830_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_0_valid : cap_relativeHlawka330Band3Box0830_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_1_valid : cap_relativeHlawka330Band3Box0830_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_2_valid : cap_relativeHlawka330Band3Box0830_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_2) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_3_valid : cap_relativeHlawka330Band3Box0830_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_4_valid : cap_relativeHlawka330Band3Box0830_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_4) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_5_valid : cap_relativeHlawka330Band3Box0830_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_5) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_6_valid : cap_relativeHlawka330Band3Box0830_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_6) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_7_valid : cap_relativeHlawka330Band3Box0830_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_7) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0830_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0830_8_valid : cap_relativeHlawka330Band3Box0830_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0830_8) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0830 : ChartReplay 64 93 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n64 (by decide) (7/5:ℚ) 25474352947919440860314447137287236371392580703770108675473430489117473386713427279651291811660620423551451390786540469911238054050879655425080146278640747316326139495320027391291596735709045720951950752556132337549338016854981489884222331518229773906881541868237276491883851772729878456859827324232831585990185026205239322300253602158907035560676580946095811146277077729531469453907640038755263082478644106331280948117363480619169341924581886734847218941283834982913732124662436915739303710987377072400736284030546101915380561599121135308743170158958839962451283830291276157117550311267725190133533169482391857242833932233599244415547313283414007179901702582284667915293763910338076504308715287586151982239949104652606615210298114992868359565798646039155684429359336804932430662213749673940732490487346952909946279482272937010961090197914449734538505550392344713965665149412219291504348180733920362767003913146327873193384387356762627325776521749286634883231719935641667348876593506570785849770234848761745283301922886803409370967081992897386681311440519927409943936929104976828185929215395363890574289919834973686019959362799481725575493598802616393793874484194280528873731145449867070369262004064236157054946067553112616163916809184605212642198524764014190007020702391358879629985080594166890136286098561590209390148589610517602854582555529129335071407587771650963620716975023779640723072983678560697665204929879437608076290598634056227276733706491245943657603842734438734672627893958871615919511096342497822792354248648774305918773334121106383020982454846314279293476137596501145736942240744971260710063270118378119876363659468561235385667578878832771012473877385553856587068150174445255654993378684844512098710264489492971029440476820528461664723901927943802604765325771872268582922542656342963761151777029174178241543560859049047222342001829327247413561327961396108358308227771678091191837135218100824769980661824213796354858266715300893704353602370441459098237118120528877983354930246438655472190164003386866892180482685698561466918126277526880559040839066802520147897079072636697404804975205030726819078418372550574816727805452986440087795770606080397150684212129004491483831516348161346870938896323581834765718346669835587055727070437891633202546843726557163909937720705275469392408142213858065029007568086365136676072028974174966812798230019196413572142504092280202672528262165785365741114117060024 j.val
  caps := ![cap_relativeHlawka330Band3Box0830_0,cap_relativeHlawka330Band3Box0830_1,cap_relativeHlawka330Band3Box0830_2,cap_relativeHlawka330Band3Box0830_3,cap_relativeHlawka330Band3Box0830_4,cap_relativeHlawka330Band3Box0830_5,cap_relativeHlawka330Band3Box0830_6,cap_relativeHlawka330Band3Box0830_7,cap_relativeHlawka330Band3Box0830_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0830_0 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999275668300215228313600922044012493502478582748799186597869250964639903846147529012847709995313648093394965021913805640822510983167508612299302757047497821497387297609191372573287651682096934580315955626703949905013819797986725416445970855235713 (-32842451337850464815111/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_1 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999215265466348208222101468650316959088750835134897792396623976285987341697766087983373262933774886225428785935726237976851504968476624048643742526688704018010911495716025598872777556520806740219453298320495803035470720793548616154316067536543873 (-16420977993987816024547/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_2 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999223392108938144481681486064110262731710699866718799056266845975622117389336945421577031750085699019406927404930587155674470340336632252503356998470451468977657546231277774373914685122253562872900092383416768222502694894597544759807445642502273 (-32842022351749311048017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_3 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999240713318305534455703853470835140459922554002671855809426177302201410764548324920293319866040617515044138129657239354610190166828138524462628822646505310403688541921909207441071877005506140822589831214219721776543455346794096814608140240019585 (-16421082199290646763983/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_4 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999179034184801141157832146853846501151449948054749192245881707633769107521120675286656779883909667793121941025494095267394791149980171361727741597092774780746103482390727959947742196322619244032949249758645929315527635074192008979240616306548865 (-32841658300672235520983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_5 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3988022925099965797299386480059503360427619029889600537347063657679146233267262236071546715268511141238371807506934325986941558215309163498278611288473830114914873961839190596765236947692478472563222610989437177850999360331827567630576677184598145 (-32750043222214554167/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_6 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999036557470161146616229959781497669320504200272118998267593856890955022547481827125402853266925178907492115357691860092898233904566694023478901878639803050792393813689201563182886396942301493951567939933645025791353500477936190205217818779156611 (-164202442321171746645169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_7 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999196459581892863782579471570783191026246627164741662986054548244346953796601882451039276911102536050565589963493987556766585346725437724855208213437370970277308003645183690575864913331969098775821833686047304093882524553684763047815224564715651 (-8210450282694327413/1782500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_8 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999781109003613901681188377539936508121957337627437233942910861893042807588340398512732356867221083385241357981048206780127496643127457466263540454667182336208802805756646101123489292415203667728525427502212351852569817766085496206994511224725768 (-164233013978872032821383/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_9 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999879514310361004741665407994370366474283762929941168793107652874070753891802509697549592738041707605252671641448244168203509330720385535914580631165186487464768911052722071884131941097521048001058358829273867985610849029222229434922742084362504 (-32847410441558409251/7130000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_10 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999873263046830838361593413344574100141052408744824880602968231561609642866598854366245533469138279401823785718630118601084364831673896966193799452395930005338241944680181702089767740970053276913508586332655730866628964387367565952096436229750915 (-32847359265019957455017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_11 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999151684906853527179175224943665138268565511516846542975809689569687494224104820872985829743043853381866820875852968826651011481273178844784315532619934348199975034683312045860516800418738780918878719441761840426355400053635673650275946030260488 (-4105179183431472816109/891250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_12 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3999236415574627934892331495383419010936461521189202690394563394205355672870157792975499084319120570965869453080818910188147746551911426116657986791469101893101110657530023497986404724017672812430464081511704512542462140288578247852829400589492488 (-32842129391708639820983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0830_13 : ReplayLeaf 93 9 := (decodeReplayLeaf 16 3994378793107206490793019226356790178503735057457326473448744279879571661404201464361212268899194136806226014794543228753362618983866963703264441765825042001913531665252459097793036730049585521763811820927502116743527796059802442589235708329812229 (-16401119165281412930983/3565000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0830 : ChartTree 93 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0830_0)
            (.leaf leaf_relativeHlawka330Band3Box0830_1))
          (.leaf leaf_relativeHlawka330Band3Box0830_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0830_3)
          (.leaf leaf_relativeHlawka330Band3Box0830_4)))
      (.leaf leaf_relativeHlawka330Band3Box0830_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0830_6)
            (.leaf leaf_relativeHlawka330Band3Box0830_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0830_8)
            (.leaf leaf_relativeHlawka330Band3Box0830_9)))
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band3Box0830_10)
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0830_11)
            (.leaf leaf_relativeHlawka330Band3Box0830_12))))
      (.leaf leaf_relativeHlawka330Band3Box0830_13))

private def supportIndex_relativeHlawka330Band3Box0830 {n : ℕ} (start : ℕ) (h : start+n≤93)
    (j : Fin n) : Fin 93 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0830_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0830.support (supportIndex_relativeHlawka330Band3Box0830 0 (by decide) j)).witness).Valid supportGridRelative7d2n64 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0830_through93 : ∀ j : Fin 29, ((model_relativeHlawka330Band3Box0830.support (supportIndex_relativeHlawka330Band3Box0830 64 (by decide) j)).witness).Valid supportGridRelative7d2n64 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0830 : ∀ j, ((model_relativeHlawka330Band3Box0830.support j).witness).Valid supportGridRelative7d2n64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0830 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0830_through64 a
    rwa [hEq] at hValid
  by_cases ht93 : j.val<93
  · let a : Fin 29 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0830 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0830_through93 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0830_0_valid : leaf_relativeHlawka330Band3Box0830_0.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0830_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_1_valid : leaf_relativeHlawka330Band3Box0830_1.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0830_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_2_valid : leaf_relativeHlawka330Band3Box0830_2.Valid model_relativeHlawka330Band3Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0830_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_3_valid : leaf_relativeHlawka330Band3Box0830_3.Valid model_relativeHlawka330Band3Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0830_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_4_valid : leaf_relativeHlawka330Band3Box0830_4.Valid model_relativeHlawka330Band3Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0830_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_5_valid : leaf_relativeHlawka330Band3Box0830_5.Valid model_relativeHlawka330Band3Box0830 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band3Box0830_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_6_valid : leaf_relativeHlawka330Band3Box0830_6.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band3Box0830_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_7_valid : leaf_relativeHlawka330Band3Box0830_7.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band3Box0830_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_8_valid : leaf_relativeHlawka330Band3Box0830_8.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0830_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_9_valid : leaf_relativeHlawka330Band3Box0830_9.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0830_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_10_valid : leaf_relativeHlawka330Band3Box0830_10.Valid model_relativeHlawka330Band3Box0830 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band3Box0830_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_11_valid : leaf_relativeHlawka330Band3Box0830_11.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band3Box0830_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_12_valid : leaf_relativeHlawka330Band3Box0830_12.Valid model_relativeHlawka330Band3Box0830 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band3Box0830_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0830_13_valid : leaf_relativeHlawka330Band3Box0830_13.Valid model_relativeHlawka330Band3Box0830 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0830) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band3Box0830_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0830 : tree_relativeHlawka330Band3Box0830.Valid model_relativeHlawka330Band3Box0830 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0830_0_valid,leaf_relativeHlawka330Band3Box0830_1_valid⟩,leaf_relativeHlawka330Band3Box0830_2_valid⟩,⟨leaf_relativeHlawka330Band3Box0830_3_valid,leaf_relativeHlawka330Band3Box0830_4_valid⟩⟩,leaf_relativeHlawka330Band3Box0830_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0830_6_valid,leaf_relativeHlawka330Band3Box0830_7_valid⟩,⟨leaf_relativeHlawka330Band3Box0830_8_valid,leaf_relativeHlawka330Band3Box0830_9_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0830_10_valid,⟨leaf_relativeHlawka330Band3Box0830_11_valid,leaf_relativeHlawka330Band3Box0830_12_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0830_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0830 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0830.orders model_relativeHlawka330Band3Box0830.signs := by
    simpa only [model_relativeHlawka330Band3Box0830,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0830.orders model_relativeHlawka330Band3Box0830.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0830.orders model_relativeHlawka330Band3Box0830.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0830.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0830_0_valid
    · exact cap_relativeHlawka330Band3Box0830_1_valid
    · exact cap_relativeHlawka330Band3Box0830_2_valid
    · exact cap_relativeHlawka330Band3Box0830_3_valid
    · exact cap_relativeHlawka330Band3Box0830_4_valid
    · exact cap_relativeHlawka330Band3Box0830_5_valid
    · exact cap_relativeHlawka330Band3Box0830_6_valid
    · exact cap_relativeHlawka330Band3Box0830_7_valid
    · exact cap_relativeHlawka330Band3Box0830_8_valid
  have hExtra : model_relativeHlawka330Band3Box0830.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0830.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0830,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0830.signs i (model_relativeHlawka330Band3Box0830.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0830 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n64,support_relativeHlawka330Band3Box0830,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0830 valid_relativeHlawka330Band3Box0830
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0830 p ha hb X h he ht

#print axioms solution

-- Prove2me | solution 1 for Hlawka330.b0r3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:54:28.644137+00:00
-- url     : https://prove2.me/submissions/ba290c45-3f79-4b13-8912-8915006580c0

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

def gridExponentsRelative529d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10224757262504, 10224757262507), (10451018902463, 10451018902466), (10678771966177, 10678771966180),
  (10908003803812, 10908003803815), (11138702057891, 11138702057894), (11370854652384, 11370854652387), (11604449782358, 11604449782361),
  (11839475904142, 11839475904145), (12075921725989, 12075921725992), (12313776199190, 12313776199193), (12553028509620, 12553028509623),
  (12793668069685, 12793668069688), (13035684510651, 13035684510654), (13279067675328, 13279067675331), (13523807611089, 13523807611092),
  (13769894563204, 13769894563207), (14017318968478, 14017318968481), (14266071449158, 14266071449161), (14516142807122, 14516142807125),
  (14767524018301, 14767524018304), (15020206227355, 15020206227358), (15274180742558, 15274180742561), (15529439030906, 15529439030909),
  (15785972713425, 15785972713428), (16043773560661, 16043773560664), (16302833488366, 16302833488369), (16563144553337, 16563144553340),
  (16824698949439, 16824698949442), (17087489003762, 17087489003765), (17351507172945, 17351507172948), (17616746039622, 17616746039625),
  (17883198309017, 17883198309020), (18150856805655, 18150856805658), (18419714470200, 18419714470203), (18689764356406, 18689764356409),
  (18960999628179, 18960999628182), (19233413556744, 19233413556747), (19506999517911, 19506999517914), (19781750989438, 19781750989441),
  (20057661548487, 20057661548490), (20334724869162, 20334724869165), (20612934720140, 20612934720143), (20892284962371, 20892284962374),
  (21172769546862, 21172769546865), (21454382512536, 21454382512539), (21737117984151, 21737117984154), (22020970170300, 22020970170303),
  (22305933361464, 22305933361467), (22592001928135, 22592001928138), (22879170318994, 22879170318997), (23167433059145, 23167433059148),
  (23456784748413, 23456784748416), (23747220059678, 23747220059681), (24038733737277, 24038733737280), (24331320595446, 24331320595449),
  (24624975516807, 24624975516810), (24919693450902, 24919693450905), (25215469412776, 25215469412779), (25512298481593, 25512298481596),
  (25810175799295, 25810175799298), (26109096569302, 26109096569305), (26409056055248, 26409056055251), (26710049579752, 26710049579755),
  (27012072523221, 27012072523224)
]

def supportGridRelative529d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative529d160n64[i.val]!⟩

theorem supportGridValidRelative529d160n64 : supportGridRelative529d160n64.Valid (529/369:ℚ) (529/369:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0030_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(126821/50000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_0_valid : cap_relativeHlawka330Band0Box0030_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(126821/50000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_1_valid : cap_relativeHlawka330Band0Box0030_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(2236501/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_2_valid : cap_relativeHlawka330Band0Box0030_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_2) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(126821/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_3_valid : cap_relativeHlawka330Band0Box0030_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(155521/12500000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_4_valid : cap_relativeHlawka330Band0Box0030_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_5_valid : cap_relativeHlawka330Band0Box0030_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4975233367139/5000000000000:ℚ),(1746/78125:ℚ),(1746/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_6_valid : cap_relativeHlawka330Band0Box0030_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_6) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0030_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623450891749/625000000000:ℚ),(2236501/100000000:ℚ),(155521/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0030_7_valid : cap_relativeHlawka330Band0Box0030_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0030_7) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0030 : ChartReplay 64 141 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n64 (by decide) (529/369:ℚ) 116241769261665642476108751339451201517825222120761709370230560677417735882006104875154745029036980075053961878510775821637674466380383140046626211426879765426228195225378520861272173133623249301766759698702439784960850204141514145939773931957098572044325333471570827258447699440582256766408135415692341989216405652114796701805868461190207190818958189032462498584035118674431561875540297385312975899244357792847431265712991286092566108297220496579218696630380411773696797095662080878948092799243659827360461821486354652905865014057523815599750718797389812380746873190745418236959257855974404601529342046543761074443229455027925412664968501324856928210380494202405021295584589796605480979487967880722002843163371619315798037682650522304106157749415227327804504059796434321144282872116704047905663385648147137698553735897234705505510345538256054648547467645715927130312659315244389061743092840131082351889604664580226398898033343114992438151987458860657473122206723621750744738895409688999198440066662704323881985896117428960283569408658833374534759351885311891241238384328071560061768031570323421316626288198404634555914762447713418158169072388282362737648687928371839275093992930551715891961015778164730220088677160591449483553423833892310604493516629963347484835698098146451536450053238280324244123154863233206649807378837049250452881844254950837349505001869850335934958672860173150978027115809682449250064883232773141906879404213294587106602986729201156754535309360738376814691022572296759880946822141745028583639800144446230116246446491746736581632119510184803954394804708206527718104851118168069642006464367245883994168732054736428884360521117344017223959357211232239260999391816111465256241641263877172922982865726067004525150018197786287645397055707254908890445809958143225219952800536007105242117516411758776092025371868966451133128023627558068456057335136227238775081594506165626264426930850533456788333141084974123729657315354396791494801931545386736303365622389790264343928191700106464758083434405135342576713687135710075446629342233447085251129123631965201684255236222849506391930113460210751178303681153260048085534359568402674285521663643202188240599211013232614249551067962130920376197864318998649722363582504529748018011896671969904950841865043435227025154238136185833715129637653057538756841368629727970186036862484990778790567825072049138788851271615316925717850149026069104499436962354761287589731033121260395350942569669486112403914447130159312495199966871785833297561416163486275703418190799218781675088884025986337298602669968867308283003866789292218958464481326983566258962267433816954557305247293085687622675594792311152086591393072067273101292962426278543990072201221491043508557200254763870940434670375674462018730736321319246058589704487980239286027077704063854368675568998441733276590190310235662780377016342532834812783256085195534785341440220687095077021448053754991542979434553221424333263498831661386697946130523935248881464410535273442021501520286780172249171107538375415348448518801737548756822708049045430765725289773131691242877190568158609527806093645375303365975408918365843757743934184318842574068359040501938801702430956799999631266364037854573681159345332413833768128145524024536981814219384328382073723563169110073898336791058164280633152306628216682489509398106089195368131663154598495875892671056487012056559091885353896109875453670786515581431651757554547920729507967222419115800592183214453341927933092484334845626721596188766777121510300730396181324030280951515154855886320115873845140365332089278720478189610902328965726799423005385993141711070784291547189256115321952550397796250193003522061355414445616 j.val
  caps := ![cap_relativeHlawka330Band0Box0030_0,cap_relativeHlawka330Band0Box0030_1,cap_relativeHlawka330Band0Box0030_2,cap_relativeHlawka330Band0Box0030_3,cap_relativeHlawka330Band0Box0030_4,cap_relativeHlawka330Band0Box0030_5,cap_relativeHlawka330Band0Box0030_6,cap_relativeHlawka330Band0Box0030_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0030_0 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641923881611151560575586705639435106480221353121854611565513898102142845539919150944707217732457504324251512540756966344836828471199341800093508004041438122949006945199860602457960090715740343680610270571624618230697469019411009500114411484704897 (-2097324196830894123/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_1 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641714386142074646168648283241773587225705958524311811322305236063093737916960587411282571123561017501613131424225653535657693219977938561916008364438011085077705067587029797804757390191282246552159495569657144498920909109149464547580963088236673 (-2097203533822959201/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_2 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641954434661658036529450787220078866687240210464519386310186467919976196389671776134624975552808436314099163133642519290992691821520114592937784328128258995350557587023200965129324667889311355990943585639750685470509274436868388947632783361036417 (-419468361790590117/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_3 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641783957495786057810689949601178486027581780091515884182147619532568679374144382208403820717200652477701857015460850626672273072834455970298196554404113207185995963072352391154377132819061513610172274242303410834577197867116800019664323127308417 (-2097243584469072801/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_4 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3625818048109539854736016551277378085454246430630510764530002277748879027901929839306476248940979089433161341701880425925932408238504084670630802941946042112440308773076648913282831693334405933201276844631987334480530608066357348438297185475575937 (-261006142083720027/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_5 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641863687152735706035024752369774645467365899351929776113353127385073786241159927072947680428099749518653296212745682211715384429419423995708272021346900104183889687160943824830639363938180180240103731309712614991172774006090638722723873844019329 (-10486447782285531/2500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_6 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641057586720435969775266581900048919436128199675668046668476273215654214772468075618144675147494563871718361869781496376431114157980316122465749039681171425105644325856167556839135022742130703551931108504758149861497074648370893488522863919137026 (-2096825325634072011/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_7 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640486064952130112483296053999629419016761798434652467692186637635153331019266263832560736926540011195367763015880259407036552156871043785217837311639525439922903943748498000947299256189448804748678234187886324104103751811169545801284842567139586 (-419299231235240343/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_8 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641471863164010089228119261426662402445720050591755853927817007012874692238274327380077722834621628159396852846931413250321425647056226187967713257996022172481711524870137176627057254401989497746929660555613351622482767142244431003303278469611778 (-419412777912667977/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_9 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640944777460635397084823298502942715496435227477126876399878045049446426146419395860510937946001415282396688063270481224735682928535330069878339332733253554273555644132118701769270870964177754403929666377253618776532484873784334758096046750073090 (-419352067033540887/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_10 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640379090204958719017014901298120997007888892577681125145136635797862019265735307619467372951368105443423630093971390542412495878799187537718706687289660918239332786561598223389530247549755476778477328660922242737717455335746382379356927844155522 (-209643456666629943/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_11 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640233800421729976929855545401910920506854096601886993115392975102877759434013488261145537256293230221920928543601872722063944450913696653522402473865798195270741760513060447918821153739871750096322074421351937575884779877106010682469814219473158 (-2096350899552241989/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_12 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640690715691970254312442090417132062797151469146566861081466939401554782577003980040178325583799380489153914367490311629435891809735342675141794374948291371642795632870844472798479824104514676886857215331740451284575433878979065540576271290908802 (-2096614009463201781/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_13 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640604682677627695936777304952944736423346697507218207181153242365480225092538568575477368184617054093426711460741127744676480566021986745835288213951737846773065051006182348037560044106085756740950531358621285141619514487959448989367219861487878 (-419312898062912457/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_14 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640231169681660712581723403672617559214389696872721906602164198719499748093247997868666327229853350486389406908439701889401481994480901784042162775396619716558738469299909253661262449997387745088996916826808995930416945801075504428989044817559815 (-104817468921890283/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_15 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3641018360041780071369920122160326574785833354117678410199942746438596967010737268746130942456879782408736623613194375776777156301394362232135221284171368293068602375076378240011383187675698008808260686421066333038089726145782669822707898257670402 (-2096802713772821901/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_16 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3640571108183080444059154702114097421668667561662796509268814952193938275927178797515062687499362643341340790103285253318407686377782958587060577790415576822987843109383326434111319371431215644124497650285542227922011071461281578457056594295423238 (-524136293896744617/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0030_17 : ReplayLeaf 141 8 := (decodeReplayLeaf 16 3638963647859991660192147898010518012724853702564878261177292860396770936536608477029881767488347677833151353820116169812223780060852768239284416080972701998061358171550707273852232891409802745507427177859622565418316864319417398846539698419171591 (-1047809740844661/250000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0030 : ChartTree 141 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0030_0)
            (.leaf leaf_relativeHlawka330Band0Box0030_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0030_2)
            (.leaf leaf_relativeHlawka330Band0Box0030_3)))
        (.leaf leaf_relativeHlawka330Band0Box0030_4))
      (.leaf leaf_relativeHlawka330Band0Box0030_5))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0030_6)
              (.leaf leaf_relativeHlawka330Band0Box0030_7))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0030_8)
              (.leaf leaf_relativeHlawka330Band0Box0030_9)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0030_10)
              (.leaf leaf_relativeHlawka330Band0Box0030_11))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0030_12)
              (.leaf leaf_relativeHlawka330Band0Box0030_13))))
        (.leaf leaf_relativeHlawka330Band0Box0030_14))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0030_15)
          (.leaf leaf_relativeHlawka330Band0Box0030_16))
        (.leaf leaf_relativeHlawka330Band0Box0030_17)))

private def supportIndex_relativeHlawka330Band0Box0030 {n : ℕ} (start : ℕ) (h : start+n≤141)
    (j : Fin n) : Fin 141 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0030_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0030.support (supportIndex_relativeHlawka330Band0Box0030 0 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0030_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0030.support (supportIndex_relativeHlawka330Band0Box0030 64 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0030_through141 : ∀ j : Fin 13, ((model_relativeHlawka330Band0Box0030.support (supportIndex_relativeHlawka330Band0Box0030 128 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0030 : ∀ j, ((model_relativeHlawka330Band0Box0030.support j).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0030 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0030_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0030 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0030_through128 a
    rwa [hEq] at hValid
  by_cases ht141 : j.val<141
  · let a : Fin 13 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0030 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0030_through141 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0030_0_valid : leaf_relativeHlawka330Band0Box0030_0.Valid model_relativeHlawka330Band0Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_1_valid : leaf_relativeHlawka330Band0Box0030_1.Valid model_relativeHlawka330Band0Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_2_valid : leaf_relativeHlawka330Band0Box0030_2.Valid model_relativeHlawka330Band0Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_3_valid : leaf_relativeHlawka330Band0Box0030_3.Valid model_relativeHlawka330Band0Box0030 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_4_valid : leaf_relativeHlawka330Band0Box0030_4.Valid model_relativeHlawka330Band0Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0030_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_5_valid : leaf_relativeHlawka330Band0Box0030_5.Valid model_relativeHlawka330Band0Box0030 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0030_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_6_valid : leaf_relativeHlawka330Band0Box0030_6.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_7_valid : leaf_relativeHlawka330Band0Box0030_7.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_8_valid : leaf_relativeHlawka330Band0Box0030_8.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_9_valid : leaf_relativeHlawka330Band0Box0030_9.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_10_valid : leaf_relativeHlawka330Band0Box0030_10.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_11_valid : leaf_relativeHlawka330Band0Box0030_11.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_12_valid : leaf_relativeHlawka330Band0Box0030_12.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0030_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_13_valid : leaf_relativeHlawka330Band0Box0030_13.Valid model_relativeHlawka330Band0Box0030 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0030_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_14_valid : leaf_relativeHlawka330Band0Box0030_14.Valid model_relativeHlawka330Band0Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0030_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_15_valid : leaf_relativeHlawka330Band0Box0030_15.Valid model_relativeHlawka330Band0Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0030_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_16_valid : leaf_relativeHlawka330Band0Box0030_16.Valid model_relativeHlawka330Band0Box0030 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0030_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0030_17_valid : leaf_relativeHlawka330Band0Box0030_17.Valid model_relativeHlawka330Band0Box0030 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0030) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0030_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0030 : tree_relativeHlawka330Band0Box0030.Valid model_relativeHlawka330Band0Box0030 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0030_0_valid,leaf_relativeHlawka330Band0Box0030_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0030_2_valid,leaf_relativeHlawka330Band0Box0030_3_valid⟩⟩,leaf_relativeHlawka330Band0Box0030_4_valid⟩,leaf_relativeHlawka330Band0Box0030_5_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0030_6_valid,leaf_relativeHlawka330Band0Box0030_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0030_8_valid,leaf_relativeHlawka330Band0Box0030_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0030_10_valid,leaf_relativeHlawka330Band0Box0030_11_valid⟩,⟨leaf_relativeHlawka330Band0Box0030_12_valid,leaf_relativeHlawka330Band0Box0030_13_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0030_14_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0030_15_valid,leaf_relativeHlawka330Band0Box0030_16_valid⟩,leaf_relativeHlawka330Band0Box0030_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0030 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0030.orders model_relativeHlawka330Band0Box0030.signs := by
    simpa only [model_relativeHlawka330Band0Box0030,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0030.orders model_relativeHlawka330Band0Box0030.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0030.orders model_relativeHlawka330Band0Box0030.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0030.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0030_0_valid
    · exact cap_relativeHlawka330Band0Box0030_1_valid
    · exact cap_relativeHlawka330Band0Box0030_2_valid
    · exact cap_relativeHlawka330Band0Box0030_3_valid
    · exact cap_relativeHlawka330Band0Box0030_4_valid
    · exact cap_relativeHlawka330Band0Box0030_5_valid
    · exact cap_relativeHlawka330Band0Box0030_6_valid
    · exact cap_relativeHlawka330Band0Box0030_7_valid
  have hExtra : model_relativeHlawka330Band0Box0030.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0030.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0030,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0030.signs i (model_relativeHlawka330Band0Box0030.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0030 p (33/10 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n64,support_relativeHlawka330Band0Box0030,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0030 valid_relativeHlawka330Band0Box0030
private def cap_relativeHlawka330Band0Box0031_5 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1997073421887/2000000000000:ℚ),(1424273/100000000:ℚ),(253457/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0031_5_valid : cap_relativeHlawka330Band0Box0031_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0031_5) (p:=(33/10:ℚ)) (caps:=![⟨(10466537721/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0031_6 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9954908581161/10000000000000:ℚ),(381091/12500000:ℚ),(252939/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0031_6_valid : cap_relativeHlawka330Band0Box0031_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0031_6) (p:=(33/10:ℚ)) (caps:=![⟨(3989368901/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3989368901/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0031_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1995042851887/2000000000000:ℚ),(253457/100000000:ℚ),(2236501/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0031_7_valid : cap_relativeHlawka330Band0Box0031_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0031_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10466537721/10000000000000:ℚ)⟩,⟨(10466537721/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0031 : ChartReplay 64 117 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative529d160n64 (by decide) (529/369:ℚ) 52243794461168590448899926363967493058205584721187972047004781738169035800768643981021247968550429616804174648529647772422946527358178469434897147806647851865858975565641964267174528229938919660165403979872063516842604397654543951123417462774263616520144480157041146975813418769758416146734375766576534954789577743066684390520692220159746502138635994493423867400884626236438045046543047839937858665490963213359560872258892098012488830206273061327734993963596680705412763301309563731506804219358028112651593112213949130290817285721644698410396453541154070419985497818117651315665847958475551113042859813094180600042351546290801240910316760315371213708970815215579019553684265253214147105544699689059300731700204891727845979289541066749026170999306059535798918907793853708883626862922401727762385810721425970029884786037816348905849755191752248977164883136041106471409259397061382928612516764508141322613822739073057370052359565186586774987955586056467729437574836833181323409676469229611234236484350027043000865024015722170986146341224731188305905997256987325336685776894610183778490562995432112173448296762700065405437867296084544858223612077159598925052917860546094467008069647164980393710396022323323066052848161575825301604882886277833875547612836919823602611283779761452654228935759516983206847919057850486503512816626701146555732308081474047821535654935142081978359522058033408109281683575992049438222191135591925911294417967484745314507958762551419379617982467123731643975321297219728319084622906973580175562192314507717394554290632573853051018207725331232203670294996547781537063358547142277341519361773774868913537918815424329337343548917739985691223572182281151343827317758233333448361566948576356182029641140398151725509528679660976686757419330206988594764345386486526328151519955695655568213848386315929708654587765722124132793646488017191312585989099317273792926718425222404540964223892669122282858180152184972206994063443473924188739759110479513686285588238561045924841593283785304383858310042654313148911794337075139757762140830844405647367416465391998976610942003086354178751862334425893475944755996715095887285947429541504047608899530267773244213165781754836016527986926980580654318821654449960394912495686974946406715974540103090508951102839003115196176877327078151463971767380401778657562984166405319799341161516035874361092947015823074068929992585421091000372670817649861252268740278489042738336951023030052138993927356253713069775760758523458348952608588447656417723615933396024319252773146465443953945300583357516934368087802006467944006995541575726209192399106678712753529446615300974049875608169600140884839736516438163054575382406702288734746606769092830392098329762876689549877255925978702276826276007774111895194244878391260717766886656358453304865208946506654566751344640818880086653458894974352898492773838640776747192030165131914398383950386945611466311158329547316127887249969308278588752848453949145423956117045239361685423158261355773391182981632354479428561721537317247757350571304831634760110411 j.val
  caps := ![cap_relativeHlawka330Band0Box0030_0,cap_relativeHlawka330Band0Box0030_1,cap_relativeHlawka330Band0Box0030_2,cap_relativeHlawka330Band0Box0030_7,cap_relativeHlawka330Band0Box0030_3,cap_relativeHlawka330Band0Box0031_5,cap_relativeHlawka330Band0Box0031_6,cap_relativeHlawka330Band0Box0031_7,cap_relativeHlawka330Band0Box0030_6,cap_relativeHlawka330Band0Box0030_5,cap_relativeHlawka330Band0Box0030_4]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0031_0 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641044719536334911114910103355182367470365615015928921651907062434392442132413240697854491386841528393991750168237821968955168090733593061079539917432852354495844568832759437456612685133396097034351719963452448375128626115529948243830811650064640 (-41936357634022341/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_1 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3640731609374235042497922695181488028550003740673596792878661055566719146484193708493440710627552183034547040053369319055932817009807312641007279513644020912236281452246734503205951998483456278013753703400916672488362958404735352609093249184989440 (-1048318803633262733/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_2 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3632419174022639804896989648837031198790001937254507496654834428642966842037206287991114575167922273970105331167673982749926281383715541381256837804191221845541474757133763562550743727952149372042100465528234257046662217402927821024516917423919232 (-1045925301378207733/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_3 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641709801882151732690739268256056904316724570631901646869987407677466197314597952330402836318062732812838273573450891998371909230729875034921665774884690480707445248692390984749439205559939085741103436978616053832215984477052070898947190083977473 (-419440187206747967/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_4 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3639460024231271159575936962129030180069885478495900447807656175582731904714928797199825111304606086332160444599330823644030927599438028423157673243796776498637877356192912799616679495547323540742660427448302042176010289926939619451460918580510977 (-2095905338302574493/500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_5 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3635919464848999549067448466991201901439609776199082150241799867266909889125163885308435377717379195764406701577412422077372759867351204612180943357052984345685228064416369118292585222204991286100280399018622082026175452919897170469585549120487554 (-41877326872325463/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_6 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641921250871082313813507115646001983648371289731881187805879532048394744918282181680521121197111021445251039275003035811936520165416256937316387460717344804531994409475739328284148932202576043625191706763581571194318575830905050466722753324155137 (-262165333577106837/62500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_7 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3640327829844005979320798784952780776418546038300045213001247494246819432226464619650695844688686936072042411206270929963978576643164015893401636616668854868664521396123597118779546370979579558336509787547095311925390269424547408500342468355719425 (-1048202510755238041/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_8 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3636969911544560590386981849032472077047875587099285995629342373018844853326872674125959389863764410292386377846099575062980324086216690753163065130755337260802410025543976804564990065501983216226694036881841161474300947758193038084442166505726082 (-104723563513307061/25000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_9 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641059331864838018776288656653216173765969560021168752591670547446398949968084172835628763809255042937439731129171649588635118526370472365542844318865522914797536453846479717895776972854467019971668767124788522048679881891625759865815100098248960 (-419365260182594907/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_10 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641292634229195067238455915069568289716483646848126936005407274918393985453781921959195612736879592296927322567499257175210641491447008187248321356690294294986118803494085110243464668312814119874294298622175498101503856576485473488688369245520128 (-524240164278029571/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_11 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641113040637340124762280063756398680797228403075601352733110890792649481296788671696492859462237073614082723244378130799723171947402186332647325691749409470202627333642701966600338671915218149387753843273089942705726339292727337470802836276846720 (-167748580390917/40000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_12 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3639572755350276808652929388685095385968410002903899099710548914447195087082455282450740071916313330468172266318587449513646641868077912177662091791355578071020951214938318742011832896237588529675115392445766637826840739865012250199134604933132416 (-1047985097379303699/250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_13 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641002106756600101820097132341554256803653113028301170858702338819406670539201667176058284103796153605595544346946000985769377638779825637372609259418769090549748629523267005497857033071282091870128976917598349845219552406005894928705563499069705 (-209679336316119241/50000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_14 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3640538888128965625172110735020960912883503125918191452453471248344608997721679809177292519542377082770485045150504390996895412235505893771512375099986586911517259906241939451930615988047045548593672991778247706849671458578184192041668434750243072 (-419305317296010343/100000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_15 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641029768597723967434035562248658956902377253303114636243187018668125345468861102724418991952497688633218901996447904187054289340078325558757670707707000756701613678586012372236447273404593894838723440560833579403552341287882109023548423266271488 (-524202327574699629/125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_16 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641558755727088485507368602786507796637769427197267618384806739093378389225150400049318070069583472307280965285293354378832686952353158797248994619287443266228765133204380298954323464498258900039476741923330619386698045350536614569143740200550656 (-41942278620661773/10000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0031_17 : ReplayLeaf 117 11 := (decodeReplayLeaf 16 3641692350438128429264329490280072634124290784891779397203438491518560643592715570785612803731493064377739940043990513105639127663050552816776066172158606142909659429110376143410605049324244686112760094084681333363589742039470440543242065504112768 (-1048595450040097013/250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0031 : ChartTree 117 11 :=
  .split 1 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band0Box0031_0)
          (.leaf leaf_relativeHlawka330Band0Box0031_1))
        (.leaf leaf_relativeHlawka330Band0Box0031_2))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0031_3)
                (.leaf leaf_relativeHlawka330Band0Box0031_4))
              (.leaf leaf_relativeHlawka330Band0Box0031_5))
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band0Box0031_6)
                (.leaf leaf_relativeHlawka330Band0Box0031_7))
              (.leaf leaf_relativeHlawka330Band0Box0031_8)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0031_9)
            (.leaf leaf_relativeHlawka330Band0Box0031_10)))
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0031_11)
          (.leaf leaf_relativeHlawka330Band0Box0031_12))))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0031_13)
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0031_14)
            (.leaf leaf_relativeHlawka330Band0Box0031_15))
          (.leaf leaf_relativeHlawka330Band0Box0031_16))
        (.leaf leaf_relativeHlawka330Band0Box0031_17)))

private def supportIndex_relativeHlawka330Band0Box0031 {n : ℕ} (start : ℕ) (h : start+n≤117)
    (j : Fin n) : Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0031_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0031.support (supportIndex_relativeHlawka330Band0Box0031 0 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0031_through117 : ∀ j : Fin 53, ((model_relativeHlawka330Band0Box0031.support (supportIndex_relativeHlawka330Band0Box0031 64 (by decide) j)).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0031 : ∀ j, ((model_relativeHlawka330Band0Box0031.support j).witness).Valid supportGridRelative529d160n64 (529/369:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0031 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0031_through64 a
    rwa [hEq] at hValid
  by_cases ht117 : j.val<117
  · let a : Fin 53 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0031 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0031_through117 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0031_0_valid : leaf_relativeHlawka330Band0Box0031_0.Valid model_relativeHlawka330Band0Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false) leaf_relativeHlawka330Band0Box0031_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_1_valid : leaf_relativeHlawka330Band0Box0031_1.Valid model_relativeHlawka330Band0Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0031_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_2_valid : leaf_relativeHlawka330Band0Box0031_2.Valid model_relativeHlawka330Band0Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0031_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_3_valid : leaf_relativeHlawka330Band0Box0031_3.Valid model_relativeHlawka330Band0Box0031 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0031_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_4_valid : leaf_relativeHlawka330Band0Box0031_4.Valid model_relativeHlawka330Band0Box0031 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0031_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_5_valid : leaf_relativeHlawka330Band0Box0031_5.Valid model_relativeHlawka330Band0Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0031_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_6_valid : leaf_relativeHlawka330Band0Box0031_6.Valid model_relativeHlawka330Band0Box0031 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band0Box0031_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_7_valid : leaf_relativeHlawka330Band0Box0031_7.Valid model_relativeHlawka330Band0Box0031 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0031_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_8_valid : leaf_relativeHlawka330Band0Box0031_8.Valid model_relativeHlawka330Band0Box0031 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0031_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_9_valid : leaf_relativeHlawka330Band0Box0031_9.Valid model_relativeHlawka330Band0Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0031_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_10_valid : leaf_relativeHlawka330Band0Box0031_10.Valid model_relativeHlawka330Band0Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0031_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_11_valid : leaf_relativeHlawka330Band0Box0031_11.Valid model_relativeHlawka330Band0Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka330Band0Box0031_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_12_valid : leaf_relativeHlawka330Band0Box0031_12.Valid model_relativeHlawka330Band0Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band0Box0031_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_13_valid : leaf_relativeHlawka330Band0Box0031_13.Valid model_relativeHlawka330Band0Box0031 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0031_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_14_valid : leaf_relativeHlawka330Band0Box0031_14.Valid model_relativeHlawka330Band0Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0031_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_15_valid : leaf_relativeHlawka330Band0Box0031_15.Valid model_relativeHlawka330Band0Box0031 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0031_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_16_valid : leaf_relativeHlawka330Band0Box0031_16.Valid model_relativeHlawka330Band0Box0031 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0031_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0031_17_valid : leaf_relativeHlawka330Band0Box0031_17.Valid model_relativeHlawka330Band0Box0031 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0031) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0031_17 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0031 : tree_relativeHlawka330Band0Box0031.Valid model_relativeHlawka330Band0Box0031 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0031_0_valid,leaf_relativeHlawka330Band0Box0031_1_valid⟩,leaf_relativeHlawka330Band0Box0031_2_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0031_3_valid,leaf_relativeHlawka330Band0Box0031_4_valid⟩,leaf_relativeHlawka330Band0Box0031_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0031_6_valid,leaf_relativeHlawka330Band0Box0031_7_valid⟩,leaf_relativeHlawka330Band0Box0031_8_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0031_9_valid,leaf_relativeHlawka330Band0Box0031_10_valid⟩⟩,⟨leaf_relativeHlawka330Band0Box0031_11_valid,leaf_relativeHlawka330Band0Box0031_12_valid⟩⟩⟩,⟨leaf_relativeHlawka330Band0Box0031_13_valid,⟨⟨⟨leaf_relativeHlawka330Band0Box0031_14_valid,leaf_relativeHlawka330Band0Box0031_15_valid⟩,leaf_relativeHlawka330Band0Box0031_16_valid⟩,leaf_relativeHlawka330Band0Box0031_17_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0031 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(529/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0031.orders model_relativeHlawka330Band0Box0031.signs := by
    simpa only [model_relativeHlawka330Band0Box0031,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0031.orders model_relativeHlawka330Band0Box0031.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0031.orders model_relativeHlawka330Band0Box0031.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0031.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0030_0_valid
    · exact cap_relativeHlawka330Band0Box0030_1_valid
    · exact cap_relativeHlawka330Band0Box0030_2_valid
    · exact cap_relativeHlawka330Band0Box0030_7_valid
    · exact cap_relativeHlawka330Band0Box0030_3_valid
    · exact cap_relativeHlawka330Band0Box0031_5_valid
    · exact cap_relativeHlawka330Band0Box0031_6_valid
    · exact cap_relativeHlawka330Band0Box0031_7_valid
    · exact cap_relativeHlawka330Band0Box0030_6_valid
    · exact cap_relativeHlawka330Band0Box0030_5_valid
    · exact cap_relativeHlawka330Band0Box0030_4_valid
  have hExtra : model_relativeHlawka330Band0Box0031.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0031.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0031,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0031.signs i (model_relativeHlawka330Band0Box0031.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0031 p (33/10 : ℝ) (529/160:ℚ) (529/369:ℚ) supportGridRelative529d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative529d160n64,support_relativeHlawka330Band0Box0031,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0031 valid_relativeHlawka330Band0Box0031
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(529/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0030 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0031 p ha hb X h he ht

#print axioms solution

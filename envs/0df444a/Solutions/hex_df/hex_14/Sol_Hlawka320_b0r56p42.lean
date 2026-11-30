-- Prove2me | solution 1 for Hlawka320.b0r56p42
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:01:16.161132+00:00
-- url     : https://prove2.me/submissions/ff2b52d4-e3ea-4973-b9b2-681e972c8498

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

def gridExponentsRelative103d32n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227468408231, 10227468408234), (10456519591635, 10456519591638), (10687140331204, 10687140331207),
  (10919317714672, 10919317714675), (11153039124975, 11153039124978), (11388292229306, 11388292229309), (11625064968731, 11625064968734),
  (11863345548319, 11863345548322), (12103122427765, 12103122427768), (12344384312470, 12344384312473), (12587120145048, 12587120145051),
  (12831319097239, 12831319097242), (13076970562200, 13076970562203), (13324064147149, 13324064147152), (13572589666350, 13572589666353),
  (13822537134412, 13822537134415), (14073896759885, 14073896759888), (14326658939139, 14326658939142), (14580814250507, 14580814250510),
  (14836353448683, 14836353448686), (15093267459351, 15093267459354), (15351547374046, 15351547374049), (15611184445221, 15611184445224),
  (15872170081521, 15872170081524), (16134495843248, 16134495843251), (16398153438002, 16398153438005), (16663134716499, 16663134716502),
  (16929431668552, 16929431668555), (17197036419207, 17197036419210), (17465941225025, 17465941225028), (17736138470510, 17736138470513),
  (18007620664663, 18007620664666), (18280380437671, 18280380437674), (18554410537712, 18554410537715), (18829703827881, 18829703827884),
  (19106253283221, 19106253283224), (19384051987866, 19384051987869), (19663093132278, 19663093132281), (19943370010583, 19943370010586),
  (20224876018003, 20224876018006), (20507604648371, 20507604648374), (20791549491728, 20791549491731), (21076704232009, 21076704232012),
  (21363062644798, 21363062644801), (21650618595163, 21650618595166), (21939366035555, 21939366035558), (22229299003781, 22229299003784),
  (22520411621037, 22520411621040), (22812698090012, 22812698090015), (23106152693037, 23106152693040), (23400769790307, 23400769790310),
  (23696543818151, 23696543818154), (23993469287352, 23993469287355), (24291540781524, 24291540781527), (24590752955533, 24590752955536),
  (24891100533974, 24891100533977), (25192578309677, 25192578309680), (25495181142276, 25495181142279), (25798903956805, 25798903956808),
  (26103741742340, 26103741742343), (26409689550683, 26409689550686), (26716742495079, 26716742495082), (27024895748967, 27024895748970),
  (27334144544777, 27334144544780)
]

def supportGridRelative103d32n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative103d32n64[i.val]!⟩

theorem supportGridValidRelative103d32n64 : supportGridRelative103d32n64.Valid (103/71:ℚ) (103/71:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (257/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (301014465373/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1669212445429/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1551014465373/1250000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1551014465373/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(257/80:ℚ)) ⟨1551014465373, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14077328168413/10000000000000 : ℝ) ^ (257/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14077328168413/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(257/80:ℚ)) ⟨14077328168413, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (257/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(15001057/12850000:ℚ),(36942423/16062500:ℚ),(709413/1000000:ℚ),(301014465373/1250000000000:ℚ),(1669212445429/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560420_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_0_valid : cap_relativeHlawka320Band0BoxCap560420_0.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_0) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(156127/50000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_1_valid : cap_relativeHlawka320Band0BoxCap560420_1.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_1) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9971729770257/10000000000000:ℚ),(1287071/50000000:ℚ),(156127/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_2_valid : cap_relativeHlawka320Band0BoxCap560420_2.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_2) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(312523/100000000:ℚ),(1443333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_3_valid : cap_relativeHlawka320Band0BoxCap560420_3.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_3) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(400000000219/400000000000:ℚ),(1443333/100000000:ℚ),(312523/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_4_valid : cap_relativeHlawka320Band0BoxCap560420_4.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_4) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1442093/100000000:ℚ),(1287071/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_5_valid : cap_relativeHlawka320Band0BoxCap560420_5.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_5) (p:=(257/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4971755694333/5000000000000:ℚ),(2571933/100000000:ℚ),(2571933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_6_valid : cap_relativeHlawka320Band0BoxCap560420_6.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_6) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(3138798421/2500000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560420_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985864887353/5000000000000:ℚ),(1287071/50000000:ℚ),(1442093/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560420_7_valid : cap_relativeHlawka320Band0BoxCap560420_7.Valid (257/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560420_7) (p:=(257/80:ℚ)) (caps:=![⟨(3138798421/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3138798421/2500000000000:ℚ),(116381051807/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(116381051807/10000000000000:ℚ),(116381051807/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560420 : ChartReplay 64 159 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n64 (by decide) (103/71:ℚ) 523431082940063488726362181977370039768923171240450757008410198772290944196540768125094933923624661043344508426938580992543762671517299640596439483370143919253136112474713178376084169136490062987162006727544048914452656527128872874626058241853322040917807264519455772974957832525719284744083636752988480600067576040903754491238424401070000741690856306007524791859180102334081021541910473986958974424902505707884216179616590155285768214978817426880770765323679474503502489034280753037552098239245465931164416173146415039519017641387234802225446233813148597676382928509003098048032653417858558498755967389520445591329547391067745090295105602602697160626459773443015938467652760045212068776069445296866967729622702606487731627491238107015144258156039855324404752275119879965659262735112075958091813274804521583174727868113830698774038479191263432285881846968595414415771471925610169326298028380536292738361743624352390545094228295561632402974833363863255587846573811907665862950563162083574768162896345902636562914349943120248735303425413579788982383117508671940855672992821272744629959135922678718336367733935502910366787440607130502091660698615849148621472174030881483493593428142637080434849844339374275299352661692691036425177196704825504653002325456829737234443639459280546578939117280844224423451855163894996209157384297688563689307153269012366390930313433156858720959258989709970060854141984082496006979420639462031528279844979423366410154042348495192565110154090085563423163948714569755898469134263144832632053079075237105142745610630209218360799811206612345670404659438840723517203426204549278803512014717338387805804851447542998555409002707276646071227797558821593936053824319493643743083666730888178937862995910058855941650894454971254456782539913551323244290320543958329557078993205804705488487878302925842057453005734614769988820104751925751961042831551966965317055847851514533353009036266058579176304179275960208405639594260795658399475309412642429408215224570463750017914937626152405650119199258408167900392491244156115282037709866425421555655617565474916253178815273459365731411508860444561102177156817137679686863571144958046669997933362307176643678492693066427362107439062156787319864246616567174621609422885765341287872166510126889479711764496135438977805824127556009980957086142160169777770062121024970297952112179655083318016373493133940841476894041208975656561642615411085820582178997142911449121358352185441897580601735593513134455365558922899369466549877359303853066766998162025033358175486874275509809547503448156247935615223191531346034702963675447248086601108508364906704488703547156436738127012184424560113856322346332344984213001366113490030961989033105201935383887136746834655178153881009043825840909235782230490538122466439307530128800652860685303321070738961350839455392739322528440268905573106516526293156564386561595312666401559052907274768802370869639172257252380787784446963148530382576585786393284013046681775145350923522001849450620614633519734021008655368050568207102437114001014476305132598851810213279759000385449913455196496624172438029988031111615139605454784295394629358857791218685912797060844730670560320781717053980890575461108669274656903658327570584074899377480832193988325766271972316396245257735659972151042565296342094404505287080547903324219174030052786422505681153595893862970004918008389774896647446845922361019631110829323538920829785386371008564845260721169512431170651668698274040601531163144602388471053647280066115976400099682577695174437852813038024776747740640436501472986685548924040663674612618511310036424617055393210563951921954448936298121674847928590361175541861343695511397646803943256889231635623918774496056441848543404430160079191869843762974025869015858481320180328556320690054006245843525045116664599052266005175988342899184604823904105835383301529958833721687189650416390409998888651974192119220259023033100175755799548783410051496851327973564639971027053794980532154122646056361628464413639578470248275603011504620074700557693981600054903739117875818405245537535262583091820548419791239383628523618928824503671397691021874605849595745345238376 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560420_0,cap_relativeHlawka320Band0BoxCap560420_1,cap_relativeHlawka320Band0BoxCap560420_2,cap_relativeHlawka320Band0BoxCap560420_3,cap_relativeHlawka320Band0BoxCap560420_4,cap_relativeHlawka320Band0BoxCap560420_5,cap_relativeHlawka320Band0BoxCap560420_6,cap_relativeHlawka320Band0BoxCap560420_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560420_0 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475996645806329284220119080672501860078591958061408147728657002218240706966583875333576199641965065244145562497431284974483047494755184049896245553038029542590228876840774670222270033606600246491452756459856146178513094640584360826112612196253825 (-10289094983590263183/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_1 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475120895879523638931091187259724499255075717134330366251896415071259271765602344562779758077980937782264229698825386767280100781929596175416869956703960493981386897181859640718466207874519099485873467576812687283161178480301250778978361075863681 (-10286502755691951758193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_2 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475899542846150451123196315830774242497978197575265902713656378076284305574364748315064597373599424037071290742600315815751749544305601265631492844038396030144509090859889397790540851592840169004098439453517580992430449838132182740132516404183169 (-128610095028518275359651/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_3 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3474982742955492786562811503636243137761531921036568477889025437803132083390982851985181951799023716430040393303315931716688944688455548521745585452467118492806365755187578629258018621286915858329661785130809811839564737933217058856828679739068545 (-514304679050761009333779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_4 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475209194976896433247128014262771737157867611086961142346290840357645132892909524156560569567617661242212531243135662294710766309067712190171836189939311369072258056306414890684377939576568276452586362260742629113115773431500763686635279486873729 (-128584549069894119947151/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_5 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3474874882612654813199250246646037598726858315443527494008596022764210537982734990330349477415931487374100033614421341183820886569348196352145171418893377102768807737268628119469280893767370243325134561706991452688194067804358866984800868844564609 (-20571548915404045238193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_6 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475191951908324332992748499699613857018434117337586027927492354307242285747499467590963701442839719685583937851995007636021894982346512279795104829718547998874227403561394355487463531641446863725321212014562228042432943262195522631078134737408129 (-514335650203481136733779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_7 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3474824742269750995897517392980689874166301407624992551977441944720687855220678412308749017080735158929629143386971865372462611350575851239422847769546724535084220393808153655123541978403134462597272408276407574279029139269216804670885986436927617 (-10285626229180046103/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_8 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3451064757513271971421083459291422283242032453199834328875219739354430996186628307756449058803661536015762337383597949977684001672537539052840896064509131623238086530777513658743632190147352704317673884393798277386735838205104088338645577414221953 (-510764770441231895234607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_9 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3476608904975310955398846009309073112449223912149903312564834258146932494423842230017701326637334822753083791416298295050550191857210554283040787561864466343964879162690862848063049116010310090230700949651566785406336198995557422701854845323120769 (-10290907180275680873193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_10 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3450689473325971555516912578832158355981470005999092532523980832318347472185182713216452519340373921154060763301117361537621556611862022322843393660498971811145869689948574805426832229811197227058912591630177023362013270331518161666498987744428161 (-20428369337467786142193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_11 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3476523418946526847626142679166850232972991121455019800696169684847279355860453603751797771735620138960622318693779337984778779224646123260514229148033247691081374970408485428258927991191251452561191162541021135174777798910022280580119554945577218 (-257266353830937192414477/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_12 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475625789597363527231668181658746689058747535292659513687544389531891213545534302961446226370968329924558647117399425229137352180915921684544279410624410987500596900431263480460146622862883808453092740975422386644394316208615400217804802146038018 (-257199930577808635535523/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_13 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3476719317917424245068402494432149802821278623793240522668652966892537689847491284216438176980665731806975575070554485774964768919567975299854482759871379079611546907322849398561669028114448931315675336111702960074853089869082575131211652993249538 (-257280850135602134214477/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_14 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475947990138514762676575548562075528988390614083459171520188206261502519478496984932180851070875119163210785834119035502636130831604552771664328338567916985900570376567855641477835630659546251131271770573123283784126204763584241495320125587976450 (-257223776714859265258779/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_15 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475439527991076121722870690991729940593474143084388951104545388465910408241255377543116946497989721530908306375226603574701702630177820015592390856927604302727369427773415514587122436365180108894539486775037526160191295218573008508157513833517186 (-257186144691041050080951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_16 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475171635301848914083308836546963179239979328820942033027473399007125290013172225833562508199310106075129517090432357868325460382865299075215095575904693927268758495262582005789588834939811816704458804398554223748180383050367931977437897244770434 (-20573305728507506438193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_17 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475610187485468078368032264654499934399267152706840181869511482198139189547008474027772094634264524914279300818230753798468911661661409192143851234200384699621189807103904828529050016774893523930905366653682780647131065998671748324255551810240642 (-257198775378907031805951/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_18 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475353182413556405597920179195268275197164093540512700497660230998865214706711037924538023031379751397780865511860486738341581128949041641473619256582555096929224688216762341521508811469595823832424017982231746740708469779225400584156041935700098 (-514359506741716276845681/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_19 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475878861582636278510649530411732552483217176495974936002013131982915273497638981276150590219594880603707082313543319647662365065258492489494878603106212132703020907214937399478001232446265218742211247238741683740107696195391734877163461066486023 (-257218659230278681539891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_20 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3476043582376673824316315990492728119161814132184427538003687599896858307677524948009150264918962877087951596847029534775860184518150372185326810871343070935481542280315071700136332810432110289852138517625610380556693804217976703055890824127181058 (-257230850175631410734193/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_21 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3475634489272444034915136375879980335569395764590752354639071642318556378677346760198543806414617604236478750217491539011170743463104120602535123951208456150798881949984779873017319918369480436707170598043207216268256430444588241666709398940676358 (-128600289271629828672921/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560420_22 : ReplayLeaf 159 8 := (decodeReplayLeaf 16 3472666154925626134994588977423543724838134714464235823138316617803708308002680539691165736619668293368605715195293539003745841346985047394746996481386513140408885584260510931529820372588146320260051394669079781045214836950948641329848266542149895 (-128490457735696679139891/32125000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560420 : ChartTree 159 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_3)))
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_5))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_7))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560420_8))
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band0BoxCap560420_9)
        (.leaf leaf_relativeHlawka320Band0BoxCap560420_10)))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_11)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_12))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_13)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_14)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_15)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_16))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_17)
              (.leaf leaf_relativeHlawka320Band0BoxCap560420_18))))
        (.leaf leaf_relativeHlawka320Band0BoxCap560420_19))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560420_20)
          (.leaf leaf_relativeHlawka320Band0BoxCap560420_21))
        (.leaf leaf_relativeHlawka320Band0BoxCap560420_22)))

private def supportIndex_relativeHlawka320Band0BoxCap560420 {n : ℕ} (start : ℕ) (h : start+n≤159)
    (j : Fin n) : Fin 159 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560420_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560420.support (supportIndex_relativeHlawka320Band0BoxCap560420 0 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560420_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560420.support (supportIndex_relativeHlawka320Band0BoxCap560420 64 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560420_through159 : ∀ j : Fin 31, ((model_relativeHlawka320Band0BoxCap560420.support (supportIndex_relativeHlawka320Band0BoxCap560420 128 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560420 : ∀ j, ((model_relativeHlawka320Band0BoxCap560420.support j).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560420 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560420_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560420 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560420_through128 a
    rwa [hEq] at hValid
  by_cases ht159 : j.val<159
  · let a : Fin 31 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560420 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560420_through159 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560420_0_valid : leaf_relativeHlawka320Band0BoxCap560420_0.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560420_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_1_valid : leaf_relativeHlawka320Band0BoxCap560420_1.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560420_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_2_valid : leaf_relativeHlawka320Band0BoxCap560420_2.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560420_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_3_valid : leaf_relativeHlawka320Band0BoxCap560420_3.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560420_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_4_valid : leaf_relativeHlawka320Band0BoxCap560420_4.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560420_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_5_valid : leaf_relativeHlawka320Band0BoxCap560420_5.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560420_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_6_valid : leaf_relativeHlawka320Band0BoxCap560420_6.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560420_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_7_valid : leaf_relativeHlawka320Band0BoxCap560420_7.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560420_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_8_valid : leaf_relativeHlawka320Band0BoxCap560420_8.Valid model_relativeHlawka320Band0BoxCap560420 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560420_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_9_valid : leaf_relativeHlawka320Band0BoxCap560420_9.Valid model_relativeHlawka320Band0BoxCap560420 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560420_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_10_valid : leaf_relativeHlawka320Band0BoxCap560420_10.Valid model_relativeHlawka320Band0BoxCap560420 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560420_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_11_valid : leaf_relativeHlawka320Band0BoxCap560420_11.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560420_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_12_valid : leaf_relativeHlawka320Band0BoxCap560420_12.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560420_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_13_valid : leaf_relativeHlawka320Band0BoxCap560420_13.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560420_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_14_valid : leaf_relativeHlawka320Band0BoxCap560420_14.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560420_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_15_valid : leaf_relativeHlawka320Band0BoxCap560420_15.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560420_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_16_valid : leaf_relativeHlawka320Band0BoxCap560420_16.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560420_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_17_valid : leaf_relativeHlawka320Band0BoxCap560420_17.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560420_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_18_valid : leaf_relativeHlawka320Band0BoxCap560420_18.Valid model_relativeHlawka320Band0BoxCap560420 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560420_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_19_valid : leaf_relativeHlawka320Band0BoxCap560420_19.Valid model_relativeHlawka320Band0BoxCap560420 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560420_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_20_valid : leaf_relativeHlawka320Band0BoxCap560420_20.Valid model_relativeHlawka320Band0BoxCap560420 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560420_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_21_valid : leaf_relativeHlawka320Band0BoxCap560420_21.Valid model_relativeHlawka320Band0BoxCap560420 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560420_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560420_22_valid : leaf_relativeHlawka320Band0BoxCap560420_22.Valid model_relativeHlawka320Band0BoxCap560420 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560420) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560420_22 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560420 : tree_relativeHlawka320Band0BoxCap560420.Valid model_relativeHlawka320Band0BoxCap560420 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560420_0_valid,leaf_relativeHlawka320Band0BoxCap560420_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560420_2_valid,leaf_relativeHlawka320Band0BoxCap560420_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560420_4_valid,leaf_relativeHlawka320Band0BoxCap560420_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560420_6_valid,leaf_relativeHlawka320Band0BoxCap560420_7_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560420_8_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560420_9_valid,leaf_relativeHlawka320Band0BoxCap560420_10_valid⟩⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560420_11_valid,leaf_relativeHlawka320Band0BoxCap560420_12_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560420_13_valid,leaf_relativeHlawka320Band0BoxCap560420_14_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560420_15_valid,leaf_relativeHlawka320Band0BoxCap560420_16_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560420_17_valid,leaf_relativeHlawka320Band0BoxCap560420_18_valid⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560420_19_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560420_20_valid,leaf_relativeHlawka320Band0BoxCap560420_21_valid⟩,leaf_relativeHlawka320Band0BoxCap560420_22_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560420 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560420.orders model_relativeHlawka320Band0BoxCap560420.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560420,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560420.orders model_relativeHlawka320Band0BoxCap560420.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560420.orders model_relativeHlawka320Band0BoxCap560420.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560420.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560420_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_7_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560420.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560420.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560420,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560420.signs i (model_relativeHlawka320Band0BoxCap560420.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560420 p (257/80 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n64,support_relativeHlawka320Band0BoxCap560420,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560420 valid_relativeHlawka320Band0BoxCap560420
private def model_relativeHlawka320Band0BoxCap560421 : ChartReplay 64 88 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative103d32n64 (by decide) (103/71:ℚ) 8399216865821237142747735774841893656521392168880907133791059978483606978399379055858111574251960067630658414560807931924495231983226141706785787209596996367279839097658452475525075312861048189148788279318766629408013763444449851092440843781034281171315176002924813790971279959715139580115669813712267881930999148293906253911426827872336044301633336074825759743068920628119834805703203524475835653591583783265603528809915906117119848454255551010593685115904761129625931750755167008201015416839534312719603413386309945902460577666294646069710336622801756067326804043889900516191329397697083039352966920880034259918286475480436979828690350027046220125021843973915477950248803542563038407662179670105744293297944476377769658813875249005556987102236335729813479326909213066102979961383365478537440110481262929081179964348822809581547472887600127966041483968752056445404725258293847451289177140796692887020962052518076186096649052773517014089482496853141553587081510030632124993817069639008576611941685566551279211136720454527886113299644522042606291374795325694169602627754885215615390332721886353923263468066493553681976566901779927330539677690017427984413699024090468587748695614393985739282444223960765749989269559435420331840495791762958944116418601075974622200155193798168766472977436293951117372161451511661214375372626608741325023797046155774957181188529881128467062094953371227141611018163050780188355382171556171100387301653231624673691598648843219680507127718336880394816645922993914068520943571999450002035053649966260878017416840980408550972438660579940630990613576072338448620313144622895207793206153946778332279179514861718596041395903068034477476048912793561556000501686338453047563778938150185516055360319454837659269103651846873037493498607031017066539027067887522355698730164318993472237664434210752058817333705220567933104263897867512309260073707874232682209782487539773038186558425601569906421205104197789820283489694371162324740953839337938053628128622850951444655526825403114248624267839706796969259926865375148820471590602966944382765548139654634599754930493622834348758535173925907437663815036994945647163742791751949373376129476463950966782254251235520811088134067375032238774134705742438000115296482149582767954777801931402210104615981711240496262560010714 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560420_3,cap_relativeHlawka320Band0BoxCap560420_0,cap_relativeHlawka320Band0BoxCap560420_1,cap_relativeHlawka320Band0BoxCap560420_2,cap_relativeHlawka320Band0BoxCap560420_7,cap_relativeHlawka320Band0BoxCap560420_4,cap_relativeHlawka320Band0BoxCap560420_6,cap_relativeHlawka320Band0BoxCap560420_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560421_0 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3475339924525484794258355493523868937995026719773870682327502556679111817602440746524062030090910398384179812733964924887842270069023368549707312677326989769242482085681373042611081260414094723470718911157040613888743969569176119812566918785265920 (-10287151006672753186193/2570000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_1 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3471735393879749111616458863314588819618095896894805677700827273348296285342389419273569718481629041667026859749484127689881795313451744387539402184751327104108822964238436603367160174782863007689118659547335723896565255253842652709508120287244544 (-20552962609967342084193/5140000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_2 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3476002219849644352456814366354591282711275244644358926493185190492759020181554885089134519488255139933630386570790850825238931339370850240600491028443668582303498678715912621060325409037853318199389365174788985728016159729800693430667279688397057 (-10289111504888217519/2570000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_3 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3469972954314958554742300959623944535488376914178326761085796435044550189840789875519914899521614478513999413262843745578110042943307081286589514859506269484405106546434279403729208710313544844566394535630716547981791458365387430152716746802974850 (-513563236319384780783779/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_4 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3475364070030873296556893448462697557629148036547857156828773271531400768339314714732197674300736583071639871910394780798407940943732435389889632043945301474848935664818750903846871175132241604741024919615551524690227081394956675602680701547835648 (-128590280264433719109651/32125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_5 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3475698382395115527968052915808902824858933568184008979415002821362934854245034562340291074318817270752066037704391798128181233503134800164994953260064494085464552708282434332793360424194090956414122879664357674993378030603266352207702423217799296 (-514410608869648656334607/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_6 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3475092192161144634889489328885084095993180794716358549429787337746156349746967808148073349023873557805306568186140895318482174447493336065758344329969259635404061525291972509837223627808277925336913290312102952618593183114408263595443707884204288 (-64290109801601492123679/16062500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_7 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3476309339217527849295672070580820935282413456936002661029263343460741927897958767451498762346353524916957475671777837017065286175650993046226652094766418985652251778697914610172311824551657315535370499095820175064090958641731906677370525355471105 (-257250507804382307314891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_8 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3471893290377764755596141986720757619863885489492319827831686270394947064256251856789846752481852584644998835191748763922290203701108335008952803459142306505404059546890823680611300282099903882690788547043095853380256670740125912767007427770138754 (-513847449078238880613561/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_9 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3476272378621902149407975817995034783558658711368184728708808395137821958769315721901557587792078487168669562400966510112513287382731864675563306337012642858308945695783489145574804682730575784627856004022160599626981149829865317108562989998502016 (-257247777607875329739891/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_10 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3474873189562115027160600006088373843385250183009574467321153418735563622943123422194904278431941203187012784640368045442167440334379564250857588276225073661367637804441623721352450866675497660790794205347999231562896724777222676169555896309510400 (-257144236188976540760523/64250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_11 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3476730596238711230360639016157866714956695332739547323855204817699015774203476867965475512821768616980516400824985188479545712207535126613924852792496940967897086879121858294175187998123427788146915484179156058379626877050575942356020351627555072 (-514563365205267337366727/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_12 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3474635276890904415466448346526292498966809231233881113002308177805552286974665880537342505095106332625404143624688176617419783069400484854400505200440936918132014032022880291394955337735952058639460311324672756824230378617649753124773028383654016 (-514253270735787352564389/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_13 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3472814908950728163622972543867192746526856608367635696635821582321101643601563467603380461164728461812251143509942900827671401805595121596310227259955418422063264246643897320622663822454794801480021750514535596651404488501684246051522137006141701 (-513983838396224317296003/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_14 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3475834191095322511392363906260590959278422587215887752280746655328351659930553179875379320631982675043573368389770457996530018093383624963143180102385469089820729913474470102795517371376622562811516044153697326502480520770096415975408470378279173 (-514430699582833502146509/128500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560421_15 : ReplayLeaf 88 8 := (decodeReplayLeaf 16 3474126085429387202489589302966390013168024314541267115715178428399359776684034925741113114457841951840064945847848852259395163257489708535463573388435991821488050966355436492091162083698049213033848891984615135973481030035156166986743790797340802 (-257088950155462105214891/64250000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560421 : ChartTree 88 8 :=
  .split 2 true
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560421_0)
            (.leaf leaf_relativeHlawka320Band0BoxCap560421_1))
          (.split 1 true
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560421_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560421_3))
            (.leaf leaf_relativeHlawka320Band0BoxCap560421_4)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560421_5))
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560421_6)
          (.split 0 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560421_7)
            (.leaf leaf_relativeHlawka320Band0BoxCap560421_8)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560421_9)))
    (.split 1 false
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560421_10)
          (.leaf leaf_relativeHlawka320Band0BoxCap560421_11))
        (.leaf leaf_relativeHlawka320Band0BoxCap560421_12))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560421_13)
          (.leaf leaf_relativeHlawka320Band0BoxCap560421_14))
        (.leaf leaf_relativeHlawka320Band0BoxCap560421_15)))

private def supportIndex_relativeHlawka320Band0BoxCap560421 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560421_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560421.support (supportIndex_relativeHlawka320Band0BoxCap560421 0 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560421_through88 : ∀ j : Fin 24, ((model_relativeHlawka320Band0BoxCap560421.support (supportIndex_relativeHlawka320Band0BoxCap560421 64 (by decide) j)).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560421 : ∀ j, ((model_relativeHlawka320Band0BoxCap560421.support j).witness).Valid supportGridRelative103d32n64 (103/71:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560421 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560421_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560421 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560421_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560421_0_valid : leaf_relativeHlawka320Band0BoxCap560421_0.Valid model_relativeHlawka320Band0BoxCap560421 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560421_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_1_valid : leaf_relativeHlawka320Band0BoxCap560421_1.Valid model_relativeHlawka320Band0BoxCap560421 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560421_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_2_valid : leaf_relativeHlawka320Band0BoxCap560421_2.Valid model_relativeHlawka320Band0BoxCap560421 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560421_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_3_valid : leaf_relativeHlawka320Band0BoxCap560421_3.Valid model_relativeHlawka320Band0BoxCap560421 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560421_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_4_valid : leaf_relativeHlawka320Band0BoxCap560421_4.Valid model_relativeHlawka320Band0BoxCap560421 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560421_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_5_valid : leaf_relativeHlawka320Band0BoxCap560421_5.Valid model_relativeHlawka320Band0BoxCap560421 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560421_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_6_valid : leaf_relativeHlawka320Band0BoxCap560421_6.Valid model_relativeHlawka320Band0BoxCap560421 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560421_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_7_valid : leaf_relativeHlawka320Band0BoxCap560421_7.Valid model_relativeHlawka320Band0BoxCap560421 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560421_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_8_valid : leaf_relativeHlawka320Band0BoxCap560421_8.Valid model_relativeHlawka320Band0BoxCap560421 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560421_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_9_valid : leaf_relativeHlawka320Band0BoxCap560421_9.Valid model_relativeHlawka320Band0BoxCap560421 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560421_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_10_valid : leaf_relativeHlawka320Band0BoxCap560421_10.Valid model_relativeHlawka320Band0BoxCap560421 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560421_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_11_valid : leaf_relativeHlawka320Band0BoxCap560421_11.Valid model_relativeHlawka320Band0BoxCap560421 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560421_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_12_valid : leaf_relativeHlawka320Band0BoxCap560421_12.Valid model_relativeHlawka320Band0BoxCap560421 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560421_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_13_valid : leaf_relativeHlawka320Band0BoxCap560421_13.Valid model_relativeHlawka320Band0BoxCap560421 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560421_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_14_valid : leaf_relativeHlawka320Band0BoxCap560421_14.Valid model_relativeHlawka320Band0BoxCap560421 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560421_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560421_15_valid : leaf_relativeHlawka320Band0BoxCap560421_15.Valid model_relativeHlawka320Band0BoxCap560421 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560421) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560421_15 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560421 : tree_relativeHlawka320Band0BoxCap560421.Valid model_relativeHlawka320Band0BoxCap560421 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560421_0_valid,leaf_relativeHlawka320Band0BoxCap560421_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560421_2_valid,leaf_relativeHlawka320Band0BoxCap560421_3_valid⟩,leaf_relativeHlawka320Band0BoxCap560421_4_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560421_5_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560421_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560421_7_valid,leaf_relativeHlawka320Band0BoxCap560421_8_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560421_9_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560421_10_valid,leaf_relativeHlawka320Band0BoxCap560421_11_valid⟩,leaf_relativeHlawka320Band0BoxCap560421_12_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560421_13_valid,leaf_relativeHlawka320Band0BoxCap560421_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560421_15_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560421 (p : ℝ) (hpa : (257/80 : ℝ)≤p) (hpb : p≤(103/32 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560421.orders model_relativeHlawka320Band0BoxCap560421.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560421,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560421.orders model_relativeHlawka320Band0BoxCap560421.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560421.orders model_relativeHlawka320Band0BoxCap560421.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560421.caps j).Valid (257/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560420_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560420_5_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560421.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560421.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560421,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560421.signs i (model_relativeHlawka320Band0BoxCap560421.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560421 p (257/80 : ℝ) (103/32:ℚ) (103/71:ℚ) supportGridRelative103d32n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative103d32n64,support_relativeHlawka320Band0BoxCap560421,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560421 valid_relativeHlawka320Band0BoxCap560421
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (257/80 : ℝ)≤p) (hb : p≤(103/32 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (15001057/12850000 : ℝ) (36942423/16062500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560420 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560421 p ha hb X h he ht

#print axioms solution

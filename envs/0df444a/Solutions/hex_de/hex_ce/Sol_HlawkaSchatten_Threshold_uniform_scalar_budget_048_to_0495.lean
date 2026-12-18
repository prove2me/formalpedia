-- Prove2me | solution 1 for HlawkaSchatten.Threshold.uniform_scalar_budget_048_to_0495
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-17T21:33:14.153619+00:00
-- url     : https://prove2.me/submissions/616c2dcf-1d60-4bfc-ae4d-ee64ec446a28

import Definitions.hex_d9.hex_8b.Def_HlawkaCombinedRay19
import Theorems.hex_5f.hex_b1.Thm_HlawkaSchatten_Threshold_uniform_scalar_budget_049_to_0495
import Definitions.hex_07.hex_82.Def_HlawkaCombinedRay41
import Definitions.hex_43.hex_0f.Def_HlawkaCombinedRay42
import Definitions.hex_10.hex_bd.Def_HlawkaCombinedRay43
import Definitions.hex_e2.hex_f0.Def_HlawkaCombinedRay44
import Definitions.hex_54.hex_93.Def_HlawkaCombinedRay49

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

open HlawkaSchatten.Threshold
open scoped BigOperators

private theorem boxRight2 {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (23/50:ℝ) ≤ w 0) (h0r : w 0 ≤ (49/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (1/2:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (7/200:ℝ) ≤ w 3) (h3r : w 3 ≤ (1/4:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonRight2.low i:ℝ))
      (fun i => (HlawkaCommonRight2.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((23/50:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((49/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((7/200:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((1/4:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonRight2.budget bounds w inside

section
open HlawkaSchatten.Threshold HlawkaCommonPower0
set_option maxRecDepth 12000
set_option maxHeartbeats 25000000
set_option linter.unusedVariables false
namespace HlawkaThinBudgetTailPiece000
private def qLo : ℚ := (11/7:ℚ)
private def qHi : ℚ := (301994/190537:ℚ)
private def cp (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qHi := by decide +kernel) := cornerPowerLinear qLo qHi x (a,b) h
private def cm (x : ℚ) (a : ℕ) (h : (powerIntervalFromScaled x (a,a+3)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,a+3) h
private def cc (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,b) h
private def ci (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x (2-qHi) (2-qLo) := by decide +kernel) := cornerPowerLinear (2-qHi) (2-qLo) x (a,b) h
variable {q : ℝ} [qRange : Fact ((qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ))]
private def rayProfiles : List RayProfile := [
  ⟨![(12/25:ℚ), (97/400:ℚ), (97/400:ℚ), (7/200:ℚ)],![(275665349/1000000000:ℚ), (2678010741/10000000000:ℚ), (4565335769/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (31/120:ℚ), (31/120:ℚ), (1/300:ℚ)],![(260895687/1000000000:ℚ), (2604433659/10000000000:ℚ), (4786609471/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (9/20:ℚ), (7/200:ℚ), (7/200:ℚ)],![(173975597/2500000000:ℚ), (2358966589/5000000000:ℚ), (2293082217/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676244201/10000000000:ℚ), (4730326057/10000000000:ℚ), (2296714871/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (97/1500:ℚ), (1/300:ℚ)],![(169823329/2500000000:ℚ), (1131034393/2500000000:ℚ), (599571139/1250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/80:ℚ), (19/80:ℚ), (7/200:ℚ)],![(541378673/2000000000:ℚ), (332681229/1250000000:ℚ), (4631656803/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/75:ℚ), (19/75:ℚ), (1/300:ℚ)],![(1279567307/5000000000:ℚ), (1282046963/5000000000:ℚ), (243838573/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)],![(139180707/2000000000:ℚ), (464219363/1000000000:ℚ), (932380567/2000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (29/1000:ℚ), (29/1000:ℚ)],![(9030111/156250000:ℚ), (1179051247/2500000000:ℚ), (1176466977/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (41/750:ℚ), (1/300:ℚ)],![(579693307/10000000000:ℚ), (454033659/1000000000:ℚ), (4879970103/10000000000:ℚ)]⟩
]
private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 0 p.weights p.coefficients)
private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel
private theorem qloPos : 0 < qLo := by norm_num [qLo]
private theorem qhiTwo : qHi < 2 := by norm_num [qHi]
private theorem qBounds : (qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ) :=
  qRange.out
private theorem qOne : 1 < q :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1
private theorem qTwo : q ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])
private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]
private def b000 : RayRectangle := ⟨⟨(-1:ℚ),(0:ℚ)⟩,⟨(-1:ℚ),(-1/2:ℚ)⟩⟩
private def v1 := cp (14040031/16777216) 7540501858213 7558700290369
private def p0 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v1,(cp (19514401/16777216) 12680641699841 12706605168826),v1,v1]⟩
private def e0 := CompactRay.plain p0
private def v4 := cp (24026055/33554432) 5889434170634 5916119041224
private def p1 : CornerPoint qLo qHi := ⟨u0p217,u0p283,![v4,(cp (34694201/33554432) 10538934664518 10543700203721),(cp (32414663/33554432) 9466997866571 9471426678892),v4]⟩
private def e1 := CompactRay.narrowSlope p1 u0p39 u0p62
private def v13 := cp (20430791/33554432) 4555085295391 4585773474037
private def v14 := cp (29900857/33554432) 8330035692975 8343042491326
private def v15 := cp (37208007/33554432) 11763483689915 11779949959868
private def p2 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![v13,v14,v13,v15]⟩
private def e2 := CompactRay.plain p2
private def p3 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![(cp (16663617/33554432) 3297631492374 3329018235657),(cp (25279423/33554432) 6383766265498 6408279081234),(cp (25052225/33554432) 6293070132590 6318006609788),(cp (33440833/33554432) 9946394030461 9946850551023)]⟩
private def e3 := CompactRay.plain p3
private def g0c : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) u0p481.cert.values.hi
private theorem g0 : MomentBlendGap q ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (g0c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g1c : ℚ := cornerBlendUpper qHi (-1:ℚ) (-3/4:ℚ) u0p513.cert.values.hi
private theorem g1 : MomentBlendGap q ((-1:ℚ):ℝ) ((-3/4:ℚ):ℝ) (g1c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v29 := cp (5127/8192) 4757928699601 4788201788793
private def v30 := cp (8185/8192) 9986460004457 9986575544282
private def v31 := cp (8199/8192) 10013431012229 10013546765147
private def p4 : CornerPoint qLo qHi := ⟨u0p217,u0p385,![v29,v30,v31,v29]⟩
private def e4 := CompactRay.narrowSlope p4 u0p39 u0p88
private def v38 := cp (7241309/8388608) 7920707488237 7936489121844
private def p5 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![(cp (5144157/8388608) 4606727278603 4637316950544),(cp (7438755/8388608) 8265732943614 8279187163414),v38,v38]⟩
private def e5 := CompactRay.plain p5
private def p6 : CornerPoint qLo qHi := ⟨u0p283,u0p385,![(cp (4641099/8388608) 3913408351768 3944884770977),(cp (6893237/8388608) 7325807357413 7345299142480),(cp (7786827/8388608) 8887081321957 8896039399848),(cp (6738251/8388608) 7066467455577 7087450161107)]⟩
private def e6 := CompactRay.narrowSlope p6 u0p62 u0p88
private def g2c : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-5/8:ℚ) u0p534.cert.values.hi
private theorem g2 : MomentBlendGap q ((-3/4:ℚ):ℝ) ((-5/8:ℚ):ℝ) (g2c:ℝ) :=
  momentBlendGap_rational_separated u0p534 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p7 : CornerPoint qLo qHi := ⟨u0p217,u0p385,![v29,v30,v31,v29]⟩
private def e7 := CompactRay.plain p7
private def p8 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![u0p189,u0p320,u0p324,u0p189]⟩
private def e8 := CompactRay.plain p8
private def p9 : CornerPoint qLo qHi := ⟨u0p415,u0p385,![(cp (20258625/33554432) 4494397027648 4525194586485),(cp (30073023/33554432) 8406183920129 8418655434850),(cp (32841537/33554432) 9665358741386 9668168283430),(cp (24452929/33554432) 6056141734817 6082132116822)]⟩
private def e9 := CompactRay.narrowSlope p9 u0p100 u0p88
private def p10 : CornerPoint qLo qHi := ⟨u0p415,u0p122,![(cp (16796661/33554432) 3339458712271 3370880747703),(cp (29340683/33554432) 8084048395291 8098743748685),(cp (33573877/33554432) 10009108033023 10009186511985),(cp (20990965/33554432) 4754615723077 4784896192458)]⟩
private def e10 := CompactRay.narrowSlope p10 u0p100 u0p4
private def g3c : ℚ := cornerBlendUpper qHi (-1:ℚ) (-7/8:ℚ) u0p535.cert.values.hi
private theorem g3 : MomentBlendGap q ((-1:ℚ):ℝ) ((-7/8:ℚ):ℝ) (g3c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g4c : ℚ := cornerBlendUpper qHi (-5/8:ℚ) (-1/2:ℚ) u0p481.cert.values.hi
private theorem g4 : MomentBlendGap q ((-5/8:ℚ):ℝ) ((-1/2:ℚ):ℝ) (g4c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p11 : CornerPoint qLo qHi := ⟨u0p283,u0p122,![(cp (16518749/33554432) 3252308636818 3283652017939),(cp (25424291/33554432) 6441846454203 6466082202904),(cp (33295965/33554432) 9878187010223 9879220859302),(cp (24907357/33554432) 6235490089678 6260689780230)]⟩
private def e11 := CompactRay.narrowSlope p11 u0p62 u0p4
private def g5c : ℚ := cornerBlendUpper qHi (-7/8:ℚ) (-3/4:ℚ) u0p513.cert.values.hi
private theorem g5 : MomentBlendGap q ((-7/8:ℚ):ℝ) ((-3/4:ℚ):ℝ) (g5c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v87 := cp (822837/2097152) 2269886924169 2298811051905
private def v88 := cp (1274315/2097152) 4540340543156 4571055934011
private def v89 := cp (1871413/2097152) 8348478473303 8361356167810
private def p12 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![v87,v88,v89,v89]⟩
private def e12 := CompactRay.narrowSlope p12 u0p4 u0p4
private def g6c : ℚ := cornerBlendUpper qHi (-3/4:ℚ) (-1/2:ℚ) u0p481.cert.values.hi
private theorem g6 : MomentBlendGap q ((-3/4:ℚ):ℝ) ((-1/2:ℚ):ℝ) (g6c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p13 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![v13,v14,v13,v15]⟩
private def p14 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![v87,v88,v89,v89]⟩
private def v93 := cp (16727815/33554432) 3317790175952 3349194490831
private def p15 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![v93,(cp (25215225/33554432) 6358090257779 6382724129877),v93,(cp (41893639/33554432) 14173688274709 14216330892226)]⟩
private def p16 : CornerPoint qLo qHi := ⟨u0p124,u0p122,![(cp (9303283/33554432) 1309169084560 1332096471607),(cp (15862541/33554432) 3049926995989 3081009767898),(cp (26080499/33554432) 6707353898246 6730266996324),(cp (34469107/33554432) 10431686013410 10435483718268)]⟩
private def g7c : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) u0p516.cert.values.hi
private theorem g7 : MomentBlendGap q ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (g7c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v103 := cp (6534973/16777216) 2243859909325 2272676177980
private def p17 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![v103,(cp (10242243/16777216) 4574074105684 4604726640395),v103,(cp (23312189/16777216) 16768694422595 16843515886606)]⟩
private def p18 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![(cp (718135/4194304) 609816893156 624557722564),(cp (1379017/4194304) 1715220720477 1741237951059),(cp (2815287/4194304) 5315987896342 5344747717426),(cp (4912439/4194304) 12819130266824 12846579023508)]⟩
private def g8c : ℚ := 4*(u0p127.cert.values.hi)
private theorem g8 : MomentBlendGap q ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (g8c:ℝ) :=
  momentBlendGap_rational_uniform u0p127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private theorem f000 : AdaptiveCornerCheck 0 rayProfiles q b000 :=
  adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3909343/4194304) (1886669/8388608) (713963/4194304) (286833/2097152) e0 e1 e2 e3 ![u0p490,u0p468,u0p492,u0p536] g0 g1) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (33177529/16777216) (6826663/4194304) (3125813/2097152) (1013631/524288) e1 e4 e5 e6 ![u0p488,u0p467,u0p493,u0p535] g1 g2) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (39895387/16777216) (2489245/1048576) (3707255/2097152) (724581/262144) e7 e8 e9 e10 ![u0p487,u0p478,u0p493,u0p513] g3 g4) (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (57437513/16777216) (1871127/524288) (8549407/2097152) (1416317/262144) e9 e10 e6 e11 ![u0p534,u0p491,u0p493,u0p465] g5 g4))) (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4619515/4194304) (1960255/4194304) (1815387/4194304) (279827/524288) e5 e11 e3 e12 ![u0p534,u0p491,u0p478,u0p478] g6 g6))) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (14634725/16777216) (86531/2097152) (804943/8388608) (-159133/2097152) (CompactRay.plain p13) (CompactRay.plain p14) (CompactRay.plain p15) (CompactRay.plain p16) ![u0p534,u0p491,u0p491,u0p514] g7 g0) (CompactRay.integerLeaf (main:=0) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (7598715/8388608) (735767/4194304) (531871/4194304) (49833/1048576) (CompactRay.plain p15) (CompactRay.plain p16) (CompactRay.plain p17) (CompactRay.plain p18) ![u0p481,u0p489,u0p489,u0p500] g8 g0))
def weights : Fin 10 → Fin 4 → ℚ := ![![(12/25:ℚ), (97/400:ℚ), (97/400:ℚ), (7/200:ℚ)], ![(12/25:ℚ), (31/120:ℚ), (31/120:ℚ), (1/300:ℚ)], ![(12/25:ℚ), (9/20:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(12/25:ℚ), (113/250:ℚ), (17/500:ℚ), (17/500:ℚ)], ![(12/25:ℚ), (113/250:ℚ), (97/1500:ℚ), (1/300:ℚ)], ![(49/100:ℚ), (19/80:ℚ), (19/80:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (19/75:ℚ), (19/75:ℚ), (1/300:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (113/250:ℚ), (29/1000:ℚ), (29/1000:ℚ)], ![(49/100:ℚ), (113/250:ℚ), (41/750:ℚ), (1/300:ℚ)]]
def coeffs : Fin 10 → Fin 3 → ℚ := ![![(275665349/1000000000:ℚ), (2678010741/10000000000:ℚ), (4565335769/10000000000:ℚ)], ![(260895687/1000000000:ℚ), (2604433659/10000000000:ℚ), (4786609471/10000000000:ℚ)], ![(173975597/2500000000:ℚ), (2358966589/5000000000:ℚ), (2293082217/5000000000:ℚ)], ![(676244201/10000000000:ℚ), (4730326057/10000000000:ℚ), (2296714871/5000000000:ℚ)], ![(169823329/2500000000:ℚ), (1131034393/2500000000:ℚ), (599571139/1250000000:ℚ)], ![(541378673/2000000000:ℚ), (332681229/1250000000:ℚ), (4631656803/10000000000:ℚ)], ![(1279567307/5000000000:ℚ), (1282046963/5000000000:ℚ), (243838573/500000000:ℚ)], ![(139180707/2000000000:ℚ), (464219363/1000000000:ℚ), (932380567/2000000000:ℚ)], ![(9030111/156250000:ℚ), (1179051247/2500000000:ℚ), (1176466977/2500000000:ℚ)], ![(579693307/10000000000:ℚ), (454033659/1000000000:ℚ), (4879970103/10000000000:ℚ)]]
omit qRange in
theorem verified (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : ((-1:ℚ):ℝ)≤x ∧ x≤((0:ℚ):ℝ)) (hy : ((-1:ℚ):ℝ)≤y ∧ y≤((-1/2:ℚ):ℝ)) :
    ∃ h, ∀ j : Fin 10, RayBudget q (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 0 x y) h := by
  letI : Fact ((qLo:ℝ)≤q ∧ q≤(qHi:ℝ)) := ⟨band⟩
  have hX : b000.horizontal.Contains x := hx
  have hY : b000.vertical.Contains y := hy
  obtain ⟨h,H⟩ := f000 (q:=q) x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv
end HlawkaThinBudgetTailPiece000
end


section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open scoped BigOperators

set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option maxHeartbeats 25000000

section
open HlawkaSchatten.Threshold
namespace HlawkaCommonThinTightChart0

theorem verified {q : ℝ} (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget q (fun i => (HlawkaThinBudgetTailPiece000.weights j i:ℝ)) (fun k => (HlawkaThinBudgetTailPiece000.coeffs j k:ℝ)) (rayPoint 0 x y) h := by
  have xBounds := abs_le.mp hx
  have yBounds := abs_le.mp hy
  rcases le_or_gt x (0:ℝ) with sideRoot | sideRoot
  · rcases le_or_gt y (0:ℝ) with side0 | side0
    · rcases le_or_gt y (-1/2:ℝ) with side00 | side00
      · apply HlawkaThinBudgetTailPiece000.verified x y band
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.1
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side00
      · rcases le_or_gt x (-1/2:ℝ) with side001 | side001
        · apply HlawkaCommonThinTightChart0Piece0010.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side001
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side00.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0
        · apply HlawkaCommonThinTightChart0Piece0011.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side001.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side00.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0
    · rcases le_or_gt y (1/2:ℝ) with side01 | side01
      · rcases le_or_gt x (-1/2:ℝ) with side010 | side010
        · apply HlawkaCommonThinTightChart0Piece0100.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01
        · rcases le_or_gt y (1/4:ℝ) with side0101 | side0101
          · rcases le_or_gt x (-1/4:ℝ) with side01010 | side01010
            · apply HlawkaCommonThinTightChart0Piece010100.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01010
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101
            · rcases le_or_gt y (1/8:ℝ) with side010101 | side010101
              · rcases le_or_gt x (-1/8:ℝ) with side0101010 | side0101010
                · apply HlawkaCommonThinTightChart0Piece01010100.verified x y band
                  · constructor
                    · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01010.le
                    · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101010
                  · constructor
                    · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0.le
                    · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010101
                · rcases le_or_gt y (1/16:ℝ) with side01010101 | side01010101
                  · apply HlawkaCommonThinTightChart0Piece010101010.verified x y band
                    · constructor
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101010.le
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
                    · constructor
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0.le
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01010101
                  · apply HlawkaCommonThinTightChart0Piece010101011.verified x y band
                    · constructor
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101010.le
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
                    · constructor
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01010101.le
                      · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010101
              · apply HlawkaCommonThinTightChart0Piece0101011.verified x y band
                · constructor
                  · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01010.le
                  · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
                · constructor
                  · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010101.le
                  · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101
          · apply HlawkaCommonThinTightChart0Piece01011.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side010.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side0101.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01
      · apply HlawkaCommonThinTightChart0Piece011.verified x y band
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.1
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot
        · constructor
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side01.le
          · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
  · rcases le_or_gt y (0:ℝ) with side1 | side1
    · apply HlawkaCommonThinTightChart0Piece10.verified x y band
      · constructor
        · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
        · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
      · constructor
        · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.1
        · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1
    · rcases le_or_gt x (1/2:ℝ) with side11 | side11
      · rcases le_or_gt y (1/2:ℝ) with side110 | side110
        · rcases le_or_gt y (1/4:ℝ) with side1100 | side1100
          · apply HlawkaCommonThinTightChart0Piece11000.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1100
          · apply HlawkaCommonThinTightChart0Piece11001.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1100.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side110
        · apply HlawkaCommonThinTightChart0Piece1101.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using sideRoot.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side110.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
      · rcases le_or_gt y (1/2:ℝ) with side111 | side111
        · apply HlawkaCommonThinTightChart0Piece1110.verified x y band
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
          · constructor
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1.le
            · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111
        · rcases le_or_gt y (3/4:ℝ) with side1111 | side1111
          · apply HlawkaCommonThinTightChart0Piece11110.verified x y band
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
            · constructor
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side111.le
              · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111
          · rcases le_or_gt x (3/4:ℝ) with side11111 | side11111
            · apply HlawkaCommonThinTightChart0Piece111110.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11111
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2
            · apply HlawkaCommonThinTightChart0Piece111111.verified x y band
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side11111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using xBounds.2
              · constructor
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using side1111.le
                · simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_zero,Rat.cast_one] using yBounds.2

end HlawkaCommonThinTightChart0
end

section
open HlawkaSchatten.Threshold HlawkaCommonPower0
set_option maxRecDepth 12000
set_option maxHeartbeats 25000000
set_option linter.unusedVariables false
namespace HlawkaCommonThinTightChart2
private def qLo : ℚ := (11/7:ℚ)
private def qHi : ℚ := (301994/190537:ℚ)
private def cp (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qHi := by decide +kernel) := cornerPowerLinear qLo qHi x (a,b) h
private def cm (x : ℚ) (a : ℕ) (h : (powerIntervalFromScaled x (a,a+3)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,a+3) h
private def cc (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x qLo qLo := by decide +kernel) := cornerPowerLinear qLo qLo x (a,b) h
private def ci (x : ℚ) (a b : ℕ) (h : (powerIntervalFromScaled x (a,b)).LinearValid x (2-qHi) (2-qLo) := by decide +kernel) := cornerPowerLinear (2-qHi) (2-qLo) x (a,b) h
variable {q : ℝ} [qRange : Fact ((qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ))]
private def rayProfiles : List RayProfile := [
  ⟨![(12/25:ℚ), (97/400:ℚ), (97/400:ℚ), (7/200:ℚ)],![(275665349/1000000000:ℚ), (2678010741/10000000000:ℚ), (4565335769/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (31/120:ℚ), (31/120:ℚ), (1/300:ℚ)],![(260895687/1000000000:ℚ), (2604433659/10000000000:ℚ), (4786609471/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (9/20:ℚ), (7/200:ℚ), (7/200:ℚ)],![(173975597/2500000000:ℚ), (2358966589/5000000000:ℚ), (2293082217/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676244201/10000000000:ℚ), (4730326057/10000000000:ℚ), (2296714871/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (97/1500:ℚ), (1/300:ℚ)],![(169823329/2500000000:ℚ), (1131034393/2500000000:ℚ), (599571139/1250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/80:ℚ), (19/80:ℚ), (7/200:ℚ)],![(541378673/2000000000:ℚ), (332681229/1250000000:ℚ), (4631656803/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/75:ℚ), (19/75:ℚ), (1/300:ℚ)],![(1279567307/5000000000:ℚ), (1282046963/5000000000:ℚ), (243838573/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)],![(139180707/2000000000:ℚ), (464219363/1000000000:ℚ), (932380567/2000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (29/1000:ℚ), (29/1000:ℚ)],![(9030111/156250000:ℚ), (1179051247/2500000000:ℚ), (1176466977/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (41/750:ℚ), (1/300:ℚ)],![(579693307/10000000000:ℚ), (454033659/1000000000:ℚ), (4879970103/10000000000:ℚ)]⟩
]
private def profiles : List CornerProfile := rayProfiles.map (fun p => cornerProfileOf 2 p.weights p.coefficients)
private theorem hp : profiles.Forall (fun p => p.Nonneg) := by decide +kernel
private theorem qloPos : 0 < qLo := by norm_num [qLo]
private theorem qhiTwo : qHi < 2 := by norm_num [qHi]
private theorem qBounds : (qLo:ℝ) ≤ q ∧ q ≤ (qHi:ℝ) :=
  qRange.out
private theorem qOne : 1 < q :=
  (show (1:ℝ) < (qLo:ℝ) by norm_num [qLo]).trans_le qBounds.1
private theorem qTwo : q ≤ 2 :=
  qBounds.2.trans (by norm_num [qHi])
private theorem qloOne : 1 ≤ qLo := by norm_num [qLo]
private def broot : RayRectangle := RayRectangle.root
private def p0 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![u0p240,u0p240,u0p240,u0p410]⟩
private def v4 := cp (6534973/16777216) 2243859909325 2272676177980
private def v5 := cp (10242243/16777216) 4574074105684 4604726640395
private def v6 := cp (23312189/16777216) 16768694422595 16843515886606
private def p1 : CornerPoint qLo qHi := ⟨u0p217,u0p118,![v4,v5,v4,v6]⟩
private def v7 := cp (3290953/33554432) 252161686137 260211865327
private def p2 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![v7,v7,(cp (30263479/33554432) 8490719290021 8502589715684),(cp (36845385/33554432) 11583830199419 11598507556856)]⟩
private def v10 := cp (15896957/33554432) 3060421731432 3091520776872
private def v11 := cp (17657475/33554432) 3614753679499 3646298813387
private def p3 : CornerPoint qLo qHi := ⟨u0p118,u0p118,![v10,v11,v11,v10]⟩
private def g0c : ℚ := 4*(u0p122.cert.values.hi)
private theorem g0 : MomentBlendGap q ((-1:ℚ):ℝ) ((0:ℚ):ℝ) (g0c:ℝ) :=
  momentBlendGap_rational_uniform u0p122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p4 : CornerPoint qLo qHi := ⟨u0p217,u0p118,![v4,v5,v4,v6]⟩
private def e4 := CompactRay.plain p4
private def v17 := cp (20430791/33554432) 4555085295391 4585773474037
private def v18 := cp (29900857/33554432) 8330035692975 8343042491326
private def v19 := cp (37208007/33554432) 11763483689915 11779949959868
private def p5 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v17,v18,v17,v19]⟩
private def e5 := CompactRay.plain p5
private def p6 : CornerPoint qLo qHi := ⟨u0p118,u0p118,![v10,v11,v11,v10]⟩
private def e6 := CompactRay.plain p6
private def v20 := cp (23930399/33554432) 5852313482676 5879147571623
private def v21 := cp (26401249/33554432) 6838567159231 6860793413158
private def v22 := cp (9624033/33554432) 1381426459726 1404974609596
private def v23 := cp (7153183/33554432) 863163446410 881409440825
private def p7 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![v20,v21,v22,v23]⟩
private def e7 := CompactRay.narrowSlope p7 u0p0 u0p4
private def g1c : ℚ := 4*(u0p124.cert.values.hi)
private theorem g1 : MomentBlendGap q ((0:ℚ):ℝ) ((1/2:ℚ):ℝ) (g1c:ℝ) :=
  momentBlendGap_rational_uniform u0p124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p8 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v17,v18,v17,v19]⟩
private def v33 := cp (14040031/16777216) 7540501858213 7558700290369
private def p9 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v33,(cp (19514401/16777216) 12680641699841 12706605168826),v33,v33]⟩
private def v35 := cp (5434821/8388608) 5026054457995 5055666277325
private def v36 := cp (7148091/8388608) 7759708010665 7776532391337
private def v37 := cp (1240517/8388608) 483440407443 496109208759
private def p10 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![v35,v36,v37,v35]⟩
private def v40 := cp (396655/1048576) 2142147977390 2170517625747
private def p11 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![(cp (920943/1048576) 8140670221635 8154982455173),(cp (1176209/1048576) 11978158677037 11996793858561),v40,v40]⟩
private def g2c : ℚ := cornerBlendUpper qHi (-1:ℚ) (-1/2:ℚ) u0p481.cert.values.hi
private theorem g2 : MomentBlendGap q ((-1:ℚ):ℝ) ((-1/2:ℚ):ℝ) (g2c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g3c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (1:ℚ) u0p481.cert.values.hi
private theorem g3 : MomentBlendGap q ((1/2:ℚ):ℝ) ((1:ℚ):ℝ) (g3c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p12 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![v35,v36,v37,v35]⟩
private def e12 := CompactRay.plain p12
private def v45 := cp (25511687/33554432) 6476978891572 6501044881094
private def v46 := cp (33208569/33554432) 9837122889990 9838502399141
private def v47 := cp (8734471/33554432) 1184590820965 1206366099841
private def v48 := cp (17123079/33554432) 3442901727478 3474391933606
private def p13 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v45,v46,v47,v48]⟩
private def e13 := CompactRay.plain p13
private def p14 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![v20,v21,v22,v23]⟩
private def e14 := CompactRay.plain p14
private def v49 := cp (28041087/33554432) 7523920086670 7542220277915
private def v50 := cp (30679169/33554432) 8676308262638 8686834127720
private def v51 := cp (5513345/33554432) 571292966761 585428698245
private def v52 := cp (2875263/33554432) 203577789211 210461215858
private def p15 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![v49,v50,v51,v52]⟩
private def e15 := CompactRay.narrowSlope p15 u0p0 u0p62
private def g4c : ℚ := 4*(u0p124.cert.values.hi)
private theorem g4 : MomentBlendGap q ((-1/2:ℚ):ℝ) ((0:ℚ):ℝ) (g4c:ℝ) :=
  momentBlendGap_rational_uniform u0p124 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def g5c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (3/4:ℚ) u0p481.cert.values.hi
private theorem g5 : MomentBlendGap q ((1/2:ℚ):ℝ) ((3/4:ℚ):ℝ) (g5c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p16 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v45,v46,v47,v48]⟩
private def v62 := cp (13251639/16777216) 6880501866217 6902504081189
private def v63 := cp (16108489/16777216) 9375652302281 9380814997778
private def v64 := cp (668727/16777216) 60518880331 63216613427
private def v65 := cp (4863031/16777216) 1404710367749 1428451531545
private def p17 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v62,v63,v64,v65]⟩
private def v68 := cp (1313737/8388608) 529440994701 542893741133
private def p18 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![(cp (7605193/8388608) 8560770112699 8572137032293),(cp (9172023/8388608) 11506215717627 11520127698044),v68,v68]⟩
private def g6c : ℚ := cornerBlendUpper qHi (-1/2:ℚ) (-1/4:ℚ) u0p516.cert.values.hi
private theorem g6 : MomentBlendGap q ((-1/2:ℚ):ℝ) ((-1/4:ℚ):ℝ) (g6c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g7c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (1:ℚ) u0p513.cert.values.hi
private theorem g7 : MomentBlendGap q ((3/4:ℚ):ℝ) ((1:ℚ):ℝ) (g7c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p19 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v62,v63,v64,v65]⟩
private def e19 := CompactRay.plain p19
private def v75 := cp (14236341/16777216) 7708290527164 7725441981039
private def v76 := cp (17220939/16777216) 10418739501695 10422421020723
private def v77 := cp (1653429/16777216) 254095983045 262190805205
private def v78 := cp (3750581/16777216) 930656817845 949718781364
private def p20 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![v75,v76,v77,v78]⟩
private def e20 := CompactRay.plain p20
private def p21 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![v49,v50,v51,v52]⟩
private def e21 := CompactRay.plain p21
private def p22 : CornerPoint qLo qHi := ⟨u0p118,u0p415,![(cp (30128835/33554432) 8430924164996 8443220506918),(cp (32785725/33554432) 9639337673878 9642361612589),(cp (3425597/33554432) 268707984509 277135958767),(cp (768707/33554432) 25158158275 26477339310)]⟩
private def e22 := CompactRay.narrowSlope p22 u0p0 u0p100
private def g8c : ℚ := 4*(u0p127.cert.values.hi)
private theorem g8 : MomentBlendGap q ((-1/4:ℚ):ℝ) ((0:ℚ):ℝ) (g8c:ℝ) :=
  momentBlendGap_rational_uniform u0p127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def g9c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (7/8:ℚ) u0p513.cert.values.hi
private theorem g9 : MomentBlendGap q ((3/4:ℚ):ℝ) ((7/8:ℚ):ℝ) (g9c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p23 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![v75,v76,v77,v78]⟩
private def v91 := cp (457767/524288) 8065018975545 8079842333559
private def v92 := cp (525273/524288) 10029538875244 10029793657430
private def v93 := cp (985/524288) 477727600 520086566
private def v94 := cp (64551/524288) 361586333171 371983242052
private def p24 : CornerPoint qLo qHi := ⟨u0p127,u0p415,![v91,v92,v93,v94]⟩
private def v95 := cp (15546959/16777216) 8862948966636 8872088714357
private def v96 := cp (18007473/16777216) 11176209136068 11186918046973
private def v97 := cp (866895/16777216) 91315419104 95051493741
private def p25 : CornerPoint qLo qHi := ⟨u0p127,u0p217,![v95,v96,v97,v97]⟩
private def g10c : ℚ := cornerBlendUpper qHi (-1/4:ℚ) (-1/8:ℚ) u0p537.cert.values.hi
private theorem g10 : MomentBlendGap q ((-1/4:ℚ):ℝ) ((-1/8:ℚ):ℝ) (g10c:ℝ) :=
  momentBlendGap_rational_separated u0p537 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def g11c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (1:ℚ) u0p535.cert.values.hi
private theorem g11 : MomentBlendGap q ((7/8:ℚ):ℝ) ((1:ℚ):ℝ) (g11c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p26 : CornerPoint qLo qHi := ⟨u0p127,u0p415,![v91,v92,v93,v94]⟩
private def e26 := CompactRay.plain p26
private def p27 : CornerPoint qLo qHi := ⟨u0p127,u0p217,![v95,v96,v97,v97]⟩
private def e27 := CompactRay.plain p27
private def v103 := cp (285673/8388608) 47158417743 49365621257
private def p28 : CornerPoint qLo qHi := ⟨u0p118,u0p217,![(cp (8102935/8388608) 9465644837522 9470084574920),(cp (8674281/8388608) 10540329984252 10545108177824),v103,v103]⟩
private def e28 := CompactRay.plain p28
private def g12c : ℚ := 4*(u0p120.cert.values.hi)
private theorem g12 : MomentBlendGap q ((-1/8:ℚ):ℝ) ((0:ℚ):ℝ) (g12c:ℝ) :=
  momentBlendGap_rational_uniform u0p120 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def v105 := cp (9495515/33554432) 1352302468802 1375604429063
private def p29 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![v105,v105,(cp (57613349/33554432) 23384568496919 23556283086869),v105]⟩
private def v108 := cp (8167195/33554432) 1064988750341 1085551622890
private def p30 : CornerPoint qLo qHi := ⟨u0p217,u0p118,![(cp (25387237/33554432) 6426972364252 6451279494151),v108,(cp (41721627/33554432) 14082344679076 14123925988826),v108]⟩
private def g13c : ℚ := 4*(u0p122.cert.values.hi)
private theorem g13 : MomentBlendGap q ((0:ℚ):ℝ) ((1:ℚ):ℝ) (g13c:ℝ) :=
  momentBlendGap_rational_uniform u0p122 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p31 : CornerPoint qLo qHi := ⟨u0p118,u0p122,![v20,v21,v22,v23]⟩
private def p32 : CornerPoint qLo qHi := ⟨u0p122,u0p118,![(cp (5079465/8388608) 4515243374159 4546004143882),(cp (3309143/8388608) 2289368904996 2318372092289),(cp (7503447/8388608) 8379955698344 8392612247249),(cp (885161/8388608) 283151216322 291901671717)]⟩
private def v117 := cp (2934767/4194304) 5677982708668 5705490575659
private def p33 : CornerPoint qLo qHi := ⟨u0p122,u0p122,![(cp (3356689/4194304) 7025169080425 7046381822773),v117,v117,(cp (837615/4194304) 778279754638 795434236172)]⟩
private def p34 : CornerPoint qLo qHi := ⟨u0p118,u0p283,![v49,v50,v51,v52]⟩
private def p35 : CornerPoint qLo qHi := ⟨u0p124,u0p122,![(cp (6286363/8388608) 6330227861368 6354992101036),(cp (6296549/8388608) 6346492644455 6371180907879),(cp (4199397/8388608) 3339750830633 3371173096735),(cp (5093/8388608) 79730668 88137398)]⟩
private def v124 := cp (29560501/33554432) 8180251824375 8194294252268
private def v125 := cp (29159755/33554432) 8005180763559 8020404147681
private def v126 := cp (12382539/33554432) 2059709814486 2087687160603
private def v127 := cp (3993931/33554432) 342721198667 352737024108
private def p36 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v124,v125,v126,v127]⟩
private def g14c : ℚ := 4*(u0p127.cert.values.hi)
private theorem g14 : MomentBlendGap q ((0:ℚ):ℝ) ((1/4:ℚ):ℝ) (g14c:ℝ) :=
  momentBlendGap_rational_uniform u0p127 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p37 : CornerPoint qLo qHi := ⟨u0p120,u0p283,![(cp (28373149/33554432) 7665625571203 7683046213947),(cp (30347107/33554432) 8527936778632 8539540302696),(cp (7278435/33554432) 887240898669 905783036064),(cp (1110173/33554432) 45049101314 47176010218)]⟩
private def e37 := CompactRay.plain p37
private def p38 : CornerPoint qLo qHi := ⟨u0p120,u0p415,![(cp (7683025/8388608) 8700046010836 8710397457370),(cp (8045615/8388608) 9359735890310 9365025691364),(cp (1229871/8388608) 476881176696 489435178422),(cp (181295/8388608) 22937996971 24159814682)]⟩
private def e38 := CompactRay.narrowSlope p38 u0p2 u0p100
private def g15c : ℚ := 4*(u0p123.cert.values.hi)
private theorem g15 : MomentBlendGap q ((0:ℚ):ℝ) ((1/16:ℚ):ℝ) (g15c:ℝ) :=
  momentBlendGap_rational_uniform u0p123 (by decide +kernel) (by decide +kernel) qloPos qBounds.1 qBounds.2 qOne qTwo
private def p39 : CornerPoint qLo qHi := ⟨u0p127,u0p283,![(cp (14463853/16777216) 7904447515377 7920335729960),(cp (14896275/16777216) 8282263171303 8295602776774),(cp (4410515/16777216) 1203251104818 1225205870202),(cp (216211/16777216) 10108137071 10721316384)]⟩
private def e39 := CompactRay.plain p39
private def p40 : CornerPoint qLo qHi := ⟨u0p127,u0p415,![(cp (31097657/33554432) 8864638211200 8873765260295),(cp (31816903/33554432) 9191789402602 9198406343364),(cp (6651079/33554432) 769124714674 786156834891),(cp (2456775/33554432) 158656595822 164370677553)]⟩
private def e40 := CompactRay.narrowSlope p40 u0p8 u0p100
private def g16c : ℚ := cornerBlendUpper qHi (1/16:ℚ) (1/8:ℚ) u0p477.cert.values.hi
private theorem g16 : MomentBlendGap q ((1/16:ℚ):ℝ) ((1/8:ℚ):ℝ) (g16c:ℝ) :=
  momentBlendGap_rational_separated u0p477 (B:=(1/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v160 := cp (15665965/16777216) 8970717220398 8979041394343
private def v161 := cp (16839891/16777216) 10058766813347 10059274439641
private def v162 := cp (1111251/16777216) 135355358769 140420562436
private def v163 := cp (62675/16777216) 1420052928 1531651093
private def p41 : CornerPoint qLo qHi := ⟨u0p118,u0p163,![v160,v161,v162,v163]⟩
private def e41 := CompactRay.narrowSlope p41 u0p0 u0p17
private def p42 : CornerPoint qLo qHi := ⟨u0p120,u0p163,![(cp (31801437/33554432) 9184708682858 9191381008772),(cp (33210275/33554432) 9837923871478 9839296652172),(cp (3850147/33554432) 323372600997 332988168287),(cp (1752995/33554432) 92923780092 96711239415)]⟩
private def e42 := CompactRay.narrowSlope p42 u0p2 u0p17
private def g17c : ℚ := cornerBlendUpper qHi (7/8:ℚ) (15/16:ℚ) u0p535.cert.values.hi
private theorem g17 : MomentBlendGap q ((7/8:ℚ):ℝ) ((15/16:ℚ):ℝ) (g17c:ℝ) :=
  momentBlendGap_rational_separated u0p535 (B:=(7/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p43 : CornerPoint qLo qHi := ⟨u0p118,u0p163,![v160,v161,v162,v163]⟩
private def e43 := CompactRay.plain p43
private def v178 := cp (2051949/2097152) 9660529936439 9663379309573
private def v179 := cp (2142355/2097152) 10340792664412 10343777626120
private def v180 := cp (176275/2097152) 197455492625 204185142216
private def p44 : CornerPoint qLo qHi := ⟨u0p120,u0p217,![v178,v179,v180,v180]⟩
private def e44 := CompactRay.narrowSlope p44 u0p2 u0p39
private def g18c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (1:ℚ) u0p466.cert.values.hi
private theorem g18 : MomentBlendGap q ((15/16:ℚ):ℝ) ((1:ℚ):ℝ) (g18c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p45 : CornerPoint qLo qHi := ⟨u0p127,u0p163,![(cp (32139201/33554432) 9339803057855 9345251715463),(cp (32872511/33554432) 9679810828047 9682501037950),(cp (5609535/33554432) 587171041403 601558816854),(cp (3512383/33554432) 279577447193 288248721116)]⟩
private def e45 := CompactRay.narrowSlope p45 u0p8 u0p17
private def p46 : CornerPoint qLo qHi := ⟨u0p120,u0p217,![v178,v179,v180,v180]⟩
private def e46 := CompactRay.plain p46
private def v196 := cp (4584633/33554432) 426468139009 438112790921
private def p47 : CornerPoint qLo qHi := ⟨u0p127,u0p217,![(cp (33164103/33554432) 9816254216569 9817808833370),(cp (33944761/33554432) 10183406293011 10185000402109),v196,v196]⟩
private def e47 := CompactRay.narrowSlope p47 u0p8 u0p39
private def p48 : CornerPoint qLo qHi := ⟨u0p124,u0p283,![v124,v125,v126,v127]⟩
private def e48 := CompactRay.plain p48
private def p49 : CornerPoint qLo qHi := ⟨u0p124,u0p415,![(cp (31650499/33554432) 9115711314997 9122920909515),(cp (31264061/33554432) 8939938175224 8948496405366),(cp (10292541/33554432) 1536575829669 1561348963390),(cp (6098237/33554432) 670290408770 685939001292)]⟩
private def e49 := CompactRay.narrowSlope p49 u0p6 u0p100
private def g19c : ℚ := cornerBlendUpper qHi (1/8:ℚ) (1/4:ℚ) u0p537.cert.values.hi
private theorem g19 : MomentBlendGap q ((1/8:ℚ):ℝ) ((1/4:ℚ):ℝ) (g19c:ℝ) :=
  momentBlendGap_rational_separated u0p537 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p50 : CornerPoint qLo qHi := ⟨u0p281,u0p415,![(cp (7847975/8388608) 8997946493767 9006062859279),(cp (7880665/8388608) 9057423374475 9065083398830),(cp (2113497/8388608) 1124867971001 1146051557442),(cp (1064921/8388608) 379562402244 390314449093)]⟩
private def e50 := CompactRay.narrowSlope p50 u0p60 u0p100
private def p51 : CornerPoint qLo qHi := ⟨u0p281,u0p163,![(cp (32426853/33554432) 9472641271709 9477024498515),(cp (32584859/33554432) 9545902963875 9549691829296),(cp (7419035/33554432) 914558855929 933430162082),(cp (5321883/33554432) 540169359333 553799832388)]⟩
private def e51 := CompactRay.narrowSlope p51 u0p60 u0p17
private def g20c : ℚ := cornerBlendUpper qHi (1/8:ℚ) (3/16:ℚ) u0p537.cert.values.hi
private theorem g20 : MomentBlendGap q ((1/8:ℚ):ℝ) ((3/16:ℚ):ℝ) (g20c:ℝ) :=
  momentBlendGap_rational_separated u0p537 (B:=(1/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p52 : CornerPoint qLo qHi := ⟨u0p124,u0p163,![(cp (32683749/33554432) 9591860601910 9595274186802),(cp (32327963/33554432) 9426895606589 9431647529729),(cp (9259291/33554432) 1299370784172 1322211390148),(cp (7162139/33554432) 864876952929 883144212785)]⟩
private def e52 := CompactRay.narrowSlope p52 u0p6 u0p17
private def g21c : ℚ := cornerBlendUpper qHi (3/16:ℚ) (1/4:ℚ) u0p473.cert.values.hi
private theorem g21 : MomentBlendGap q ((3/16:ℚ):ℝ) ((1/4:ℚ):ℝ) (g21c:ℝ) :=
  momentBlendGap_rational_separated u0p473 (B:=(3/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v238 := cp (1598547/8388608) 722575580956 738970717315
private def p53 : CornerPoint qLo qHi := ⟨u0p281,u0p217,![(cp (8362925/8388608) 9951517433309 9951930427323),(cp (8414291/8388608) 10048153744844 10048569474524),v238,v238]⟩
private def e53 := CompactRay.narrowSlope p53 u0p60 u0p39
private def p54 : CornerPoint qLo qHi := ⟨u0p281,u0p292,![(cp (4117563/4194304) 9711563462500 9713990846758),(cp (4139973/4194304) 9795470812872 9797199448471),(cp (863173/4194304) 816253176858 833905363056),(cp (732101/4194304) 628720345025 643750287089)]⟩
private def e54 := CompactRay.narrowSlope p54 u0p60 u0p66
private def p55 : CornerPoint qLo qHi := ⟨u0p124,u0p292,![(cp (33163577/33554432) 9816007453443 9817564138571),(cp (32896711/33554432) 9691107794524 9693704597134),(cp (8779463/33554432) 1194276707907 1216145465626),(cp (7730887/33554432) 976233730290 995822574940)]⟩
private def e55 := CompactRay.narrowSlope p55 u0p6 u0p66
private def g22c : ℚ := cornerBlendUpper qHi (15/16:ℚ) (31/32:ℚ) u0p466.cert.values.hi
private theorem g22 : MomentBlendGap q ((15/16:ℚ):ℝ) ((31/32:ℚ):ℝ) (g22c:ℝ) :=
  momentBlendGap_rational_separated u0p466 (B:=(15/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v263 := cp (4220363/16777216) 1122072412495 1143227643511
private def p56 : CornerPoint qLo qHi := ⟨u0p124,u0p217,![(cp (16751157/16777216) 9975392955346 9975602817362),(cp (16803275/16777216) 10024418846324 10024629412428),v263,v263]⟩
private def e56 := CompactRay.narrowSlope p56 u0p6 u0p39
private def g23c : ℚ := cornerBlendUpper qHi (31/32:ℚ) (1:ℚ) u0p492.cert.values.hi
private theorem g23 : MomentBlendGap q ((31/32:ℚ):ℝ) ((1:ℚ):ℝ) (g23c:ℝ) :=
  momentBlendGap_rational_separated u0p492 (B:=(31/32:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v267 := cp (7687715/8388608) 8708464975047 8718754429353
private def v268 := cp (6992349/8388608) 7493454610507 7511940953558
private def v269 := cp (4895197/8388608) 4258395612787 4289551228097
private def v270 := cp (2798045/8388608) 1754826080516 1781096844784
private def p57 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v267,v268,v269,v270]⟩
private def g24c : ℚ := cornerBlendUpper qHi (1/4:ℚ) (1/2:ℚ) u0p516.cert.values.hi
private theorem g24 : MomentBlendGap q ((1/4:ℚ):ℝ) ((1/2:ℚ):ℝ) (g24c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p58 : CornerPoint qLo qHi := ⟨u0p122,u0p283,![v267,v268,v269,v270]⟩
private def e58 := CompactRay.plain p58
private def p59 : CornerPoint qLo qHi := ⟨u0p122,u0p415,![(cp (32671127/33554432) 9585990182918 9589451808513),(cp (30243433/33554432) 8481807022895 8493741156994),(cp (17660521/33554432) 3615742052583 3647287297296),(cp (13466217/33554432) 2352640559837 2381890767125)]⟩
private def e59 := CompactRay.narrowSlope p59 u0p4 u0p100
private def p60 : CornerPoint qLo qHi := ⟨u0p285,u0p415,![(cp (32103407/33554432) 9323321799945 9328901534337),(cp (30811153/33554432) 8735543134592 8745632734059),(cp (14033937/33554432) 2511771690116 2541579540825),(cp (9839633/33554432) 1430796790897 1454750256147)]⟩
private def e60 := CompactRay.narrowSlope p60 u0p64 u0p100
private def p61 : CornerPoint qLo qHi := ⟨u0p285,u0p163,![(cp (4137109/4194304) 9784732602189 9786551002246),(cp (3989355/4194304) 9236674131110 9242938911591),(cp (1630059/4194304) 2235845096519 2264627630905),(cp (1367915/4194304) 1693386100431 1719260207212)]⟩
private def e61 := CompactRay.narrowSlope p61 u0p64 u0p17
private def g25c : ℚ := cornerBlendUpper qHi (1/4:ℚ) (3/8:ℚ) u0p516.cert.values.hi
private theorem g25 : MomentBlendGap q ((1/4:ℚ):ℝ) ((3/8:ℚ):ℝ) (g25c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p62 : CornerPoint qLo qHi := ⟨u0p382,u0p163,![(cp (32881293/33554432) 9683909850969 9686566181608),(cp (32130419/33554432) 9335758413357 9341239261179),(cp (11158899/33554432) 1746562719670 1772781226017),(cp (9061747/33554432) 1255707982066 1278154070490)]⟩
private def e62 := CompactRay.narrowSlope p62 u0p85 u0p17
private def p63 : CornerPoint qLo qHi := ⟨u0p382,u0p292,![(cp (33293755/33554432) 9877147835747 9878190449999),(cp (32766533/33554432) 9630395826350 9633493302815),(cp (10746437/33554432) 1645353397959 1670904092798),(cp (9697861/33554432) 1398260294553 1421948325039)]⟩
private def e63 := CompactRay.narrowSlope p63 u0p85 u0p66
private def g26c : ℚ := cornerBlendUpper qHi (1/4:ℚ) (5/16:ℚ) u0p516.cert.values.hi
private theorem g26 : MomentBlendGap q ((1/4:ℚ):ℝ) ((5/16:ℚ):ℝ) (g26c:ℝ) :=
  momentBlendGap_rational_separated u0p516 (B:=(1/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p64 : CornerPoint qLo qHi := ⟨u0p285,u0p292,![(cp (33384129/33554432) 9919675918242 9920359063726),(cp (32676159/33554432) 9588330377940 9591772856146),(cp (12753215/33554432) 2158287876638 2186731111201),(cp (11704639/33554432) 1883870480552 1910914914944)]⟩
private def e64 := CompactRay.narrowSlope p64 u0p64 u0p66
private def g27c : ℚ := cornerBlendUpper qHi (5/16:ℚ) (3/8:ℚ) u0p474.cert.values.hi
private theorem g27 : MomentBlendGap q ((5/16:ℚ):ℝ) ((3/8:ℚ):ℝ) (g27c:ℝ) :=
  momentBlendGap_rational_separated u0p474 (B:=(5/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v328 := cp (5266541/16777216) 1593880302458 1619071027413
private def p65 : CornerPoint qLo qHi := ⟨u0p382,u0p217,![(cp (16753555/16777216) 9977656408743 9977846988261),(cp (16800877/16777216) 10022170871804 10022362031790),v328,v328]⟩
private def e65 := CompactRay.narrowSlope p65 u0p85 u0p39
private def v334 := cp (12625635/33554432) 2124167254593 2152453695160
private def p66 : CornerPoint qLo qHi := ⟨u0p285,u0p217,![(cp (33511709/33554432) 9979827066767 9979999150234),(cp (33597155/33554432) 10020015407049 10020187963641),v334,v334]⟩
private def e66 := CompactRay.narrowSlope p66 u0p64 u0p39
private def p67 : CornerPoint qLo qHi := ⟨u0p122,u0p163,![(cp (16660623/16777216) 9890077378414 9891010869381),(cp (15845233/16777216) 9133962492364 9141030397686),(cp (8505201/16777216) 3407062420813 3438532055949),(cp (7456625/16777216) 2765742357374 2796263331250)]⟩
private def e67 := CompactRay.narrowSlope p67 u0p4 u0p17
private def g28c : ℚ := cornerBlendUpper qHi (3/8:ℚ) (1/2:ℚ) u0p533.cert.values.hi
private theorem g28 : MomentBlendGap q ((3/8:ℚ):ℝ) ((1/2:ℚ):ℝ) (g28c:ℝ) :=
  momentBlendGap_rational_separated u0p533 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p68 : CornerPoint qLo qHi := ⟨u0p122,u0p292,![(cp (33419967/33554432) 9936559186016 9937099197182),(cp (32640321/33554432) 9571668061111 9575246764314),(cp (16911681/33554432) 3375776017199 3407225062402),(cp (15863105/33554432) 3050098873596 3081181914509)]⟩
private def e68 := CompactRay.narrowSlope p68 u0p4 u0p66
private def p69 : CornerPoint qLo qHi := ⟨u0p413,u0p292,![(cp (33412533/33554432) 9933056160520 9933625889898),(cp (32647755/33554432) 9575123503723 9578673976668),(cp (14821963/33554432) 2738957554284 2769413072595),(cp (13773387/33554432) 2438262797745 2467824131021)]⟩
private def e69 := CompactRay.narrowSlope p69 u0p98 u0p66
private def v367 := cp (7359159/16777216) 2708663533235 2739042317000
private def p70 : CornerPoint qLo qHi := ⟨u0p413,u0p217,![(cp (16758089/16777216) 9981936533712 9982090638704),(cp (16796343/16777216) 10017921032363 10018075516675),v367,v367]⟩
private def e70 := CompactRay.narrowSlope p70 u0p98 u0p39
private def g29c : ℚ := cornerBlendUpper qHi (3/8:ℚ) (7/16:ℚ) u0p533.cert.values.hi
private theorem g29 : MomentBlendGap q ((3/8:ℚ):ℝ) ((7/16:ℚ):ℝ) (g29c:ℝ) :=
  momentBlendGap_rational_separated u0p533 (B:=(3/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v373 := cp (16739701/33554432) 3321527447510 3352934904823
private def p71 : CornerPoint qLo qHi := ⟨u0p122,u0p217,![(cp (33591947/33554432) 10017574719017 10017726215371),(cp (33516917/33554432) 9982285373928 9982436505476),v373,v373]⟩
private def e71 := CompactRay.narrowSlope p71 u0p4 u0p39
private def g30c : ℚ := cornerBlendUpper qHi (7/16:ℚ) (1/2:ℚ) u0p475.cert.values.hi
private theorem g30 : MomentBlendGap q ((7/16:ℚ):ℝ) ((1/2:ℚ):ℝ) (g30c:ℝ) :=
  momentBlendGap_rational_separated u0p475 (B:=(7/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p72 : CornerPoint qLo qHi := ⟨u0p122,u0p124,![(cp (1516493/2097152) 5982103512448 6008407212583),(cp (1104947/2097152) 3621789652454 3653335525053),(cp (1629235/2097152) 6702161982918 6725101812736),(cp (56371/2097152) 32411478029 34037282249)]⟩
private def v382 := cp (13555707/33554432) 2377468804290 2406811937125
private def p73 : CornerPoint qLo qHi := ⟨u0p217,u0p124,![(cp (28387333/33554432) 7671700221316 7689082659620),v382,(cp (38721531/33554432) 12524113309445 12548413871043),v382]⟩
private def v385 := cp (971423/1048576) 8859162490679 8868330692718
private def v386 := cp (601441/1048576) 4143612583804 4174902399097
private def v387 := cp (1125729/1048576) 11180296872923 11191044946518
private def p74 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v385,v386,v387,v386]⟩
private def v389 := cp (14520507/16777216) 7953576080256 7969141402506
private def v390 := cp (10645317/16777216) 4862647096139 4892676851190
private def v391 := cp (14839621/16777216) 8232393409595 8246077939644
private def v392 := cp (6451013/16777216) 2198339579665 2226960965153
private def p75 : CornerPoint qLo qHi := ⟨u0p283,u0p122,![v389,v390,v391,v392]⟩
private def v393 := cp (31382093/33554432) 8993491559661 9001641972179
private def v394 := cp (27338163/33554432) 7227184542597 7247252637820
private def v395 := cp (18949555/33554432) 4042873635569 4074258906494
private def p76 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![v393,v394,v394,v395]⟩
private def p77 : CornerPoint qLo qHi := ⟨u0p283,u0p122,![v389,v390,v391,v392]⟩
private def e77 := CompactRay.plain p77
private def p78 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![v393,v394,v394,v395]⟩
private def e78 := CompactRay.narrowSlope p78 u0p62 u0p62
private def p79 : CornerPoint qLo qHi := ⟨u0p217,u0p122,![v385,v386,v387,v386]⟩
private def e79 := CompactRay.narrowSlope p79 u0p39 u0p4
private def v403 := cp (12777829/16777216) 6494681508133 6518661344889
private def p80 : CornerPoint qLo qHi := ⟨u0p217,u0p283,![(cp (16582299/16777216) 9816486438712 9818039109017),v403,(cp (16972133/16777216) 10183172937345 10184764999846),v403]⟩
private def e80 := CompactRay.narrowSlope p80 u0p39 u0p62
private def p81 : CornerPoint qLo qHi := ⟨u0p283,u0p283,![v393,v394,v394,v395]⟩
private def e81 := CompactRay.plain p81
private def p82 : CornerPoint qLo qHi := ⟨u0p283,u0p415,![(cp (33183503/33554432) 9825356965313 9826835247701),(cp (29731057/33554432) 8255184728406 8268711939051),(cp (25536753/33554432) 6487068216287 6511085154726),(cp (21342449/33554432) 4881417238811 4911401335247)]⟩
private def e82 := CompactRay.narrowSlope p82 u0p62 u0p100
private def p83 : CornerPoint qLo qHi := ⟨u0p385,u0p415,![(cp (33017295/33554432) 9747470878037 9749599987267),(cp (29897265/33554432) 8328449692599 8341467577173),(cp (21508657/33554432) 4941806486802 4971639526617),(cp (17314353/33554432) 3504056748957 3535574714980)]⟩
private def e83 := CompactRay.narrowSlope p83 u0p88 u0p100
private def p84 : CornerPoint qLo qHi := ⟨u0p385,u0p163,![(cp (8335035/8388608) 9898967206711 9899825585899),(cp (7917893/8388608) 9125332751467 9132467690524),(cp (5296453/8388608) 4824756683935 4854876724954),(cp (4772165/8388608) 4090012964168 4121356201720)]⟩
private def e84 := CompactRay.narrowSlope p84 u0p88 u0p17
private def g31c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (5/8:ℚ) u0p481.cert.values.hi
private theorem g31 : MomentBlendGap q ((1/2:ℚ):ℝ) ((5/8:ℚ):ℝ) (g31c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p85 : CornerPoint qLo qHi := ⟨u0p385,u0p292,![(cp (16723613/16777216) 9949407983984 9949838901810),(cp (16306531/16777216) 9559001579035 9562683674424),(cp (10539363/16777216) 4786160975817 4816370377089),(cp (10015075/16777216) 4414324788549 4445255959616)]⟩
private def e85 := CompactRay.narrowSlope p85 u0p88 u0p66
private def p86 : CornerPoint qLo qHi := ⟨u0p454,u0p292,![(cp (33427019/33554432) 9939882628015 9940394434816),(cp (32633269/33554432) 9568390603693 9571996073287),(cp (19001781/33554432) 4060548118421 4091918175858),(cp (17953205/33554432) 3711176940050 3742722112850)]⟩
private def e86 := CompactRay.narrowSlope p86 u0p114 u0p66
private def v454 := cp (2339175/4194304) 3963309262274 3994754813059
private def p87 : CornerPoint qLo qHi := ⟨u0p454,u0p217,![(cp (4214425/4194304) 10075488143758 10076140754316),(cp (4174183/4194304) 9924072612472 9924718506722),v454,v454]⟩
private def e87 := CompactRay.narrowSlope p87 u0p114 u0p39
private def g32c : ℚ := cornerBlendUpper qHi (1/2:ℚ) (9/16:ℚ) u0p481.cert.values.hi
private theorem g32 : MomentBlendGap q ((1/2:ℚ):ℝ) ((9/16:ℚ):ℝ) (g32c:ℝ) :=
  momentBlendGap_rational_separated u0p481 (B:=(1/2:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v461 := cp (20803503/33554432) 4687491701323 4717917444863
private def p88 : CornerPoint qLo qHi := ⟨u0p385,u0p217,![(cp (33722449/33554432) 10078798584945 10079479927675),(cp (33386415/33554432) 9920752535529 9921426560840),v461,v461]⟩
private def e88 := CompactRay.narrowSlope p88 u0p88 u0p39
private def g33c : ℚ := cornerBlendUpper qHi (9/16:ℚ) (5/8:ℚ) u0p476.cert.values.hi
private theorem g33 : MomentBlendGap q ((9/16:ℚ):ℝ) ((5/8:ℚ):ℝ) (g33c:ℝ) :=
  momentBlendGap_rational_separated u0p476 (B:=(9/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p89 : CornerPoint qLo qHi := ⟨u0p283,u0p163,![(cp (33357173/33554432) 9906983940995 9907774527370),(cp (31654539/33554432) 9117555593786 9124750884683),(cp (25363083/33554432) 6417283381935 6441636852247),(cp (23265931/33554432) 5596857840189 5624663809044)]⟩
private def e89 := CompactRay.narrowSlope p89 u0p62 u0p17
private def g34c : ℚ := cornerBlendUpper qHi (5/8:ℚ) (3/4:ℚ) u0p534.cert.values.hi
private theorem g34 : MomentBlendGap q ((5/8:ℚ):ℝ) ((3/4:ℚ):ℝ) (g34c:ℝ) :=
  momentBlendGap_rational_separated u0p534 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p90 : CornerPoint qLo qHi := ⟨u0p136,u0p163,![(cp (33348849/33554432) 9903065876461 9903889602471),(cp (31662863/33554432) 9121355972615 9128521779055),(cp (23274255/33554432) 5600031938285 5627826430698),(cp (21177103/33554432) 4821613532091 4851740949081)]⟩
private def e90 := CompactRay.narrowSlope p90 u0p9 u0p17
private def v485 := cp (2861715/4194304) 5455607145156 5483908191756
private def p91 : CornerPoint qLo qHi := ⟨u0p136,u0p217,![(cp (4216173/4194304) 10082055873900 10082765496699),(cp (4172435/4194304) 9917486552682 9918188241534),v485,v485]⟩
private def e91 := CompactRay.narrowSlope p91 u0p9 u0p39
private def g35c : ℚ := cornerBlendUpper qHi (5/8:ℚ) (11/16:ℚ) u0p534.cert.values.hi
private theorem g35 : MomentBlendGap q ((5/8:ℚ):ℝ) ((11/16:ℚ):ℝ) (g35c:ℝ) :=
  momentBlendGap_rational_separated u0p534 (B:=(5/8:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v492 := cp (6246009/8388608) 6265943019838 6291004062539
private def p92 : CornerPoint qLo qHi := ⟨u0p283,u0p217,![(cp (8434055/8388608) 10085267038270 10086004549628),(cp (8343161/8388608) 9914267581537 9914996526821),v492,v492]⟩
private def e92 := CompactRay.narrowSlope p92 u0p62 u0p39
private def g36c : ℚ := cornerBlendUpper qHi (11/16:ℚ) (3/4:ℚ) u0p464.cert.values.hi
private theorem g36 : MomentBlendGap q ((11/16:ℚ):ℝ) ((3/4:ℚ):ℝ) (g36c:ℝ) :=
  momentBlendGap_rational_separated u0p464 (B:=(11/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p93 : CornerPoint qLo qHi := ⟨u0p415,u0p283,![(cp (32494555/33554432) 9504006743470 9508136092121),(cp (26225701/33554432) 6766637283028 6789242733331),(cp (30420005/33554432) 8560428012161 8571797402520),(cp (22031397/33554432) 5133515775410 5162827993049)]⟩
private def e93 := CompactRay.narrowSlope p93 u0p100 u0p62
private def v505 := cp (14783255/16777216) 8182887560313 8196911964100
private def p94 : CornerPoint qLo qHi := ⟨u0p415,u0p415,![(cp (16674025/16777216) 9902689821306 9903516727362),v505,v505,(cp (12686103/16777216) 6420942290243 6445278275347)]⟩
private def e94 := CompactRay.narrowSlope p94 u0p100 u0p100
private def p95 : CornerPoint qLo qHi := ⟨u0p415,u0p145,![(cp (33072829/33554432) 9773468998399 9775381447626),(cp (27744579/33554432) 7398213646345 7417275136211),(cp (29841731/33554432) 8303943571008 8317132428816),(cp (23550275/33554432) 5705659103101 5733063007279)]⟩
private def e95 := CompactRay.narrowSlope p95 u0p100 u0p12
private def v521 := cp (3444795/4194304) 7319665215814 7339193223653
private def p96 : CornerPoint qLo qHi := ⟨u0p217,u0p145,![(cp (4157381/4194304) 9860833387599 9862013488687),v521,(cp (4231227/4194304) 10138682388285 10139885105856),v521]⟩
private def e96 := CompactRay.narrowSlope p96 u0p39 u0p12
private def g37c : ℚ := cornerBlendUpper qHi (3/4:ℚ) (13/16:ℚ) u0p513.cert.values.hi
private theorem g37 : MomentBlendGap q ((3/4:ℚ):ℝ) ((13/16:ℚ):ℝ) (g37c:ℝ) :=
  momentBlendGap_rational_separated u0p513 (B:=(3/4:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def v527 := cp (7329933/8388608) 8074901120760 8089658052323
private def p97 : CornerPoint qLo qHi := ⟨u0p217,u0p415,![(cp (8398707/8388608) 10018924850173 10019087995916),v527,(cp (8378509/8388608) 9980925441754 9981088164509),v527]⟩
private def e97 := CompactRay.narrowSlope p97 u0p39 u0p100
private def g38c : ℚ := cornerBlendUpper qHi (13/16:ℚ) (7/8:ℚ) u0p465.cert.values.hi
private theorem g38 : MomentBlendGap q ((13/16:ℚ):ℝ) ((7/8:ℚ):ℝ) (g38c:ℝ) :=
  momentBlendGap_rational_separated u0p465 (B:=(13/16:ℚ)) (by decide +kernel) (by decide +kernel) (by decide +kernel) qhiTwo qBounds.1 qBounds.2 qOne qTwo
private def p98 : CornerPoint qLo qHi := ⟨u0p415,u0p163,![(cp (33510817/33554432) 9979406042717 9979581714018),(cp (31500895/33554432) 9047513417867 9055249707517),(cp (29403743/33554432) 8111603653107 8126112978248),(cp (27306591/33554432) 7213960197976 7234104705392)]⟩
private def e98 := CompactRay.narrowSlope p98 u0p100 u0p17
private def v542 := cp (3645615/4194304) 8007428260389 8022636688102
private def p99 : CornerPoint qLo qHi := ⟨u0p415,u0p217,![(cp (4218705/4194304) 10091572073200 10092364368835),(cp (4169903/4194304) 9907949424112 9908731842256),v542,v542]⟩
private def e99 := CompactRay.narrowSlope p99 u0p100 u0p39
private def v547 := cp (31166295/33554432) 8895669309324 8904562602268
private def p100 : CornerPoint qLo qHi := ⟨u0p217,u0p163,![(cp (33845417/33554432) 10136611971943 10137796612167),v547,(cp (33263447/33554432) 9862900640264 9864063332620),v547]⟩
private def e100 := CompactRay.narrowSlope p100 u0p39 u0p17
private def v553 := cp (31401947/33554432) 9002511294751 9010592754207
private def p101 : CornerPoint qLo qHi := ⟨u0p163,u0p163,![(cp (33609765/33554432) 10025925879338 10026149457677),v553,v553,(cp (29304795/33554432) 8068381912310 8083182676637)]⟩
private def e101 := CompactRay.narrowSlope p101 u0p17 u0p17
private def v560 := cp (1928737/2097152) 8757409974304 8767337662609
private def p102 : CornerPoint qLo qHi := ⟨u0p163,u0p217,![(cp (2134495/2097152) 10281236892360 10283693083629),(cp (2059809/2097152) 9719246679572 9721610335432),v560,v560]⟩
private def e102 := CompactRay.narrowSlope p102 u0p17 u0p39
private def p103 : CornerPoint qLo qHi := ⟨u0p217,u0p217,![u0p449,u0p434,u0p434,u0p434]⟩
private def e103 := CompactRay.plain p103
private theorem froot : AdaptiveCornerCheck 2 rayProfiles q broot :=
  adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (13950205/16777216) (1042803/4194304) (880259/16777216) (694513/16777216) (CompactRay.plain p0) (CompactRay.plain p1) (CompactRay.plain p2) (CompactRay.plain p3) ![u0p481,u0p534,u0p491,u0p461] g0 g0) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (13950205/16777216) (177583/4194304) (880259/16777216) (-672597/8388608) e4 e5 e6 e7 ![u0p488,u0p491,u0p534,u0p500] g0 g1) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (895217/1048576) (576095/8388608) (24093/262144) (-81621/4194304) (CompactRay.plain p8) (CompactRay.plain p9) (CompactRay.plain p10) (CompactRay.plain p11) ![u0p491,u0p468,u0p490,u0p536] g2 g3) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (6874063/8388608) (2613/131072) (1068193/16777216) (-338285/2097152) e12 e13 e14 e15 ![u0p490,u0p478,u0p474,u0p487] g4 g5) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (192483/262144) (317805/4194304) (227961/4194304) (40995/1048576) (CompactRay.plain p16) (CompactRay.plain p11) (CompactRay.plain p17) (CompactRay.plain p18) ![u0p466,u0p536,u0p483,u0p485] g6 g7) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3366559/4194304) (2351/524288) (1262617/16777216) (-14793/65536) e19 e20 e21 e22 ![u0p491,u0p493,u0p473,u0p474] g8 g9) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (106963/1048576) (225791/1048576) (-228161/2097152) (37815/65536) (CompactRay.plain p23) (CompactRay.plain p18) (CompactRay.plain p24) (CompactRay.plain p25) ![u0p466,u0p494,u0p473,u0p516] g10 g11) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2333965/1048576) (-185753/2097152) (657179/4194304) (-486075/262144) e26 e27 e22 e28 ![u0p492,u0p494,u0p537,u0p537] g12 g11)))))))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (910867/2097152) (1042803/4194304) (880259/16777216) (-1642859/8388608) (CompactRay.plain p2) (CompactRay.plain p3) (CompactRay.plain p29) (CompactRay.plain p30) ![u0p489,u0p485,u0p505,u0p536] g13 g0) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3967705/8388608) (177583/4194304) (880259/16777216) (748895/2097152) (CompactRay.plain p3) (CompactRay.plain p31) (CompactRay.plain p32) (CompactRay.plain p33) ![u0p465,u0p465,u0p491,u0p481] g1 g1) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3587973/4194304) (2613/131072) (1068193/16777216) (-304361/1048576) (CompactRay.plain p31) (CompactRay.plain p34) (CompactRay.plain p35) (CompactRay.plain p36) ![u0p491,u0p466,u0p485,u0p510] g14 g5) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (585933/262144) (2351/524288) (1262617/16777216) (-271203/131072) e21 e22 e37 e38 ![u0p466,u0p478,u0p510,u0p497] g15 g9) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-639981/1048576) (-450799/2097152) (2123165/8388608) (23625/16384) e37 e38 e39 e40 ![u0p466,u0p492,u0p511,u0p497] g16 g9)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1427301/1048576) (-154519/1048576) (3491711/16777216) (66879/32768) e22 e41 e38 e42 ![u0p492,u0p493,u0p507,u0p477] g15 g17) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-42969/262144) (-15617/524288) (410609/4194304) (50063/65536) e43 e28 e42 e44 ![u0p478,u0p467,u0p537,u0p497] g15 g18)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (293917/1048576) (-24277/524288) (1770493/16777216) (27793/65536) e38 e42 e40 e45 ![u0p492,u0p478,u0p510,u0p537] g16 g17) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (638137/1048576) (437/32768) (832423/16777216) (4845/65536) e42 e46 e45 e47 ![u0p478,u0p493,u0p473,u0p507] g16 g18)))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (984639/2097152) (-9547/131072) (1981729/16777216) (79953/262144) e39 e40 e48 e49 ![u0p492,u0p492,u0p533,u0p473] g19 g9) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (662059/1048576) (-3075/524288) (1034209/16777216) (6591/65536) e40 e45 e50 e51 ![u0p492,u0p478,u0p511,u0p473] g20 g17) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (766135/1048576) (4257/524288) (721981/16777216) (1703/65536) e50 e51 e49 e52 ![u0p478,u0p478,u0p474,u0p510] g21 g17)) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (760099/1048576) (5891/262144) (588499/16777216) (55/65536) e45 e47 e51 e53 ![u0p478,u0p493,u0p516,u0p510] g20 g18) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-111505/524288) (-5677/32768) (3574651/16777216) (33823/32768) e51 e54 e52 e55 ![u0p478,u0p478,u0p511,u0p516] g21 g22) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-2260363/524288) (-504285/524288) (8195847/8388608) (172459/32768) e54 e53 e55 e56 ![u0p478,u0p493,u0p511,u0p511] g21 g23))))))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (725421/2097152) (-369223/2097152) (801331/4194304) (517701/1048576) (CompactRay.plain p35) (CompactRay.plain p36) (CompactRay.plain p33) (CompactRay.plain p57) ![u0p466,u0p535,u0p488,u0p482] g24 g5) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1985559/4194304) (-162577/2097152) (245681/2097152) (169731/524288) e48 e49 e58 e59 ![u0p478,u0p466,u0p486,u0p483] g24 g9) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (543627/1048576) (-16061/262144) (1612013/16777216) (39785/131072) e49 e52 e60 e61 ![u0p478,u0p492,u0p475,u0p482] g25 g17) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-292487/262144) (-56251/131072) (7362403/16777216) (33683/16384) e52 e55 e62 e63 ![u0p478,u0p478,u0p482,u0p474] g26 g22) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-2923153/1048576) (-514199/524288) (4032107/4194304) (125205/32768) e62 e63 e61 e64 ![u0p478,u0p478,u0p483,u0p533] g27 g22)) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-742111/262144) (-315977/524288) (5091283/8388608) (62691/16384) e55 e56 e63 e65 ![u0p478,u0p493,u0p482,u0p482] g26 g23) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1700823/1048576) (-58971/262144) (3844461/16777216) (85775/32768) e63 e65 e64 e66 ![u0p478,u0p493,u0p483,u0p483] g27 g23)))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-819353/524288) (-974927/1048576) (14706011/16777216) (171673/65536) e60 e61 e59 e67 ![u0p478,u0p492,u0p485,u0p484] g28 g17) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-1891651/1048576) (-328577/524288) (1242427/2097152) (23567/8192) e61 e64 e67 e68 ![u0p478,u0p478,u0p485,u0p481] g28 g22) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (278187/1048576) (126549/262144) (-8029599/16777216) (23935/32768) e64 e66 e69 e70 ![u0p478,u0p493,u0p484,u0p484] g29 g23) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3159527/1048576) (224747/131072) (-28198979/16777216) (-68335/32768) e69 e70 e68 e71 ![u0p493,u0p493,u0p485,u0p481] g30 g23))))))))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (3319231/8388608) (-87207/524288) (1528733/16777216) (236483/524288) (CompactRay.plain p32) (CompactRay.plain p72) (CompactRay.plain p30) (CompactRay.plain p73) ![u0p535,u0p485,u0p514,u0p483] g3 g14) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2186871/4194304) (1713259/4194304) (-441091/8388608) (-108579/2097152) (CompactRay.plain p72) (CompactRay.plain p33) (CompactRay.plain p73) (CompactRay.plain p74) ![u0p466,u0p488,u0p495,u0p486] g3 g24)) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-138217/524288) (-1407791/2097152) (519905/1048576) (1556269/1048576) (CompactRay.plain p33) (CompactRay.plain p57) (CompactRay.plain p75) (CompactRay.plain p76) ![u0p466,u0p490,u0p491,u0p486] g5 g5) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (406437/1048576) (533587/2097152) (31007/4194304) (262017/1048576) e77 e78 e79 e80 ![u0p478,u0p490,u0p494,u0p489] g7 g5)) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (2849929/4194304) (-60829/2097152) (59177/4194304) (118857/524288) e58 e59 e81 e82 ![u0p478,u0p491,u0p490,u0p487] g5 g9) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-707713/524288) (-910639/1048576) (12919771/16777216) (163637/65536) e59 e67 e83 e84 ![u0p478,u0p492,u0p487,u0p486] g31 g17) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (291151/262144) (459027/524288) (-453457/524288) (-8365/65536) e67 e68 e84 e85 ![u0p478,u0p478,u0p487,u0p534] g31 g22) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (4649955/1048576) (320879/131072) (-40122403/16777216) (-116401/32768) e68 e71 e86 e87 ![u0p493,u0p478,u0p486,u0p476] g32 g23) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (620471/1048576) (117485/524288) (-3857047/16777216) (6579/16384) e86 e87 e85 e88 ![u0p493,u0p478,u0p487,u0p534] g33 g23)))) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-78753/1048576) (-1259/65536) (-446959/16777216) (149175/131072) e83 e84 e82 e89 ![u0p478,u0p492,u0p489,u0p488] g34 g17) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1013257/1048576) (648527/1048576) (-10475099/16777216) (887/32768) e84 e88 e90 e91 ![u0p493,u0p478,u0p488,u0p464] g35 g18) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (254483/262144) (651673/1048576) (-2631631/4194304) (93/4096) e90 e91 e89 e92 ![u0p493,u0p478,u0p489,u0p513] g36 g18))))) (adaptiveCornerCheck_split _ true (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-293925/131072) (-1347937/524288) (37003295/16777216) (947915/262144) e81 e82 e93 e94 ![u0p478,u0p491,u0p466,u0p489] g9 g9) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-4378779/2097152) (-1458233/524288) (18276733/8388608) (30239/8192) e93 e95 e80 e96 ![u0p478,u0p490,u0p493,u0p490] g11 g37) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (337275/262144) (299317/262144) (-4231269/4194304) (-60559/131072) e95 e94 e96 e97 ![u0p493,u0p491,u0p493,u0p535] g11 g38))) (adaptiveCornerCheck_split _ false (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1779963/2097152) (50593/65536) (-12071773/16777216) (10903/131072) e82 e89 e94 e98 ![u0p478,u0p492,u0p491,u0p490] g9 g17) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (-39963/524288) (-171815/1048576) (661943/4194304) (2191/2048) e89 e92 e98 e99 ![u0p493,u0p478,u0p491,u0p535] g9 g18)) (adaptiveCornerCheck_split _ true (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1539941/1048576) (1500563/1048576) (-10585603/8388608) (-43911/65536) e94 e98 e97 e100 ![u0p493,u0p492,u0p478,u0p466] g11 g17) (adaptiveCornerCheck_split _ false (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (687451/131072) (5056401/1048576) (-9433213/2097152) (-75833/16384) e98 e99 e101 e102 ![u0p493,u0p478,u0p466,u0p466] g17 g18) (CompactRay.integerLeaf (main:=2) (ps:=rayProfiles) qloOne qhiTwo qBounds qOne hp
    _ (1379981/262144) (5213421/1048576) (-18942611/4194304) (-39225/8192) e101 e102 e100 e103 ![u0p467,u0p478,u0p478,u0p492] g18 g18))))))))))
def weights : Fin 10 → Fin 4 → ℚ := ![![(12/25:ℚ), (97/400:ℚ), (97/400:ℚ), (7/200:ℚ)], ![(12/25:ℚ), (31/120:ℚ), (31/120:ℚ), (1/300:ℚ)], ![(12/25:ℚ), (9/20:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(12/25:ℚ), (113/250:ℚ), (17/500:ℚ), (17/500:ℚ)], ![(12/25:ℚ), (113/250:ℚ), (97/1500:ℚ), (1/300:ℚ)], ![(49/100:ℚ), (19/80:ℚ), (19/80:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (19/75:ℚ), (19/75:ℚ), (1/300:ℚ)], ![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)], ![(49/100:ℚ), (113/250:ℚ), (29/1000:ℚ), (29/1000:ℚ)], ![(49/100:ℚ), (113/250:ℚ), (41/750:ℚ), (1/300:ℚ)]]
def coeffs : Fin 10 → Fin 3 → ℚ := ![![(275665349/1000000000:ℚ), (2678010741/10000000000:ℚ), (4565335769/10000000000:ℚ)], ![(260895687/1000000000:ℚ), (2604433659/10000000000:ℚ), (4786609471/10000000000:ℚ)], ![(173975597/2500000000:ℚ), (2358966589/5000000000:ℚ), (2293082217/5000000000:ℚ)], ![(676244201/10000000000:ℚ), (4730326057/10000000000:ℚ), (2296714871/5000000000:ℚ)], ![(169823329/2500000000:ℚ), (1131034393/2500000000:ℚ), (599571139/1250000000:ℚ)], ![(541378673/2000000000:ℚ), (332681229/1250000000:ℚ), (4631656803/10000000000:ℚ)], ![(1279567307/5000000000:ℚ), (1282046963/5000000000:ℚ), (243838573/500000000:ℚ)], ![(139180707/2000000000:ℚ), (464219363/1000000000:ℚ), (932380567/2000000000:ℚ)], ![(9030111/156250000:ℚ), (1179051247/2500000000:ℚ), (1176466977/2500000000:ℚ)], ![(579693307/10000000000:ℚ), (454033659/1000000000:ℚ), (4879970103/10000000000:ℚ)]]
omit qRange in
theorem verified (x y : ℝ) (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h, ∀ j : Fin 10, RayBudget q (fun i => (weights j i:ℝ)) (fun k => (coeffs j k:ℝ))
      (rayPoint 2 x y) h := by
  letI : Fact ((qLo:ℝ)≤q ∧ q≤(qHi:ℝ)) := ⟨band⟩
  have hX : broot.horizontal.Contains x := by
    simpa [broot,RayRectangle.root,RatInterval.Contains] using abs_le.mp hx
  have hY : broot.vertical.Contains y := by
    simpa [broot,RayRectangle.root,RatInterval.Contains] using abs_le.mp hy
  obtain ⟨h,H⟩ := froot (q:=q) x y hX hY
  refine ⟨h,?_⟩
  intro j
  have Hv := List.forall_iff_forall_mem.mp H (rayProfiles.get j) (List.get_mem _ _)
  fin_cases j <;> exact Hv
end HlawkaCommonThinTightChart2
end

section
open Set HlawkaSchatten.Threshold
open scoped BigOperators
namespace HlawkaCommonThinTight

def low : Fin 4 → ℚ := ![(12/25:ℚ), (0:ℚ), (0:ℚ), (1/300:ℚ)]
def high : Fin 4 → ℚ := ![(49/100:ℚ), (113/250:ℚ), (1/2:ℚ), (7/200:ℚ)]
def profiles : Fin 10 → RayProfile := ![
  ⟨![(12/25:ℚ), (97/400:ℚ), (97/400:ℚ), (7/200:ℚ)],![(275665349/1000000000:ℚ), (2678010741/10000000000:ℚ), (4565335769/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (31/120:ℚ), (31/120:ℚ), (1/300:ℚ)],![(260895687/1000000000:ℚ), (2604433659/10000000000:ℚ), (4786609471/10000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (9/20:ℚ), (7/200:ℚ), (7/200:ℚ)],![(173975597/2500000000:ℚ), (2358966589/5000000000:ℚ), (2293082217/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (17/500:ℚ), (17/500:ℚ)],![(676244201/10000000000:ℚ), (4730326057/10000000000:ℚ), (2296714871/5000000000:ℚ)]⟩,
  ⟨![(12/25:ℚ), (113/250:ℚ), (97/1500:ℚ), (1/300:ℚ)],![(169823329/2500000000:ℚ), (1131034393/2500000000:ℚ), (599571139/1250000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/80:ℚ), (19/80:ℚ), (7/200:ℚ)],![(541378673/2000000000:ℚ), (332681229/1250000000:ℚ), (4631656803/10000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (19/75:ℚ), (19/75:ℚ), (1/300:ℚ)],![(1279567307/5000000000:ℚ), (1282046963/5000000000:ℚ), (243838573/500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (11/25:ℚ), (7/200:ℚ), (7/200:ℚ)],![(139180707/2000000000:ℚ), (464219363/1000000000:ℚ), (932380567/2000000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (29/1000:ℚ), (29/1000:ℚ)],![(9030111/156250000:ℚ), (1179051247/2500000000:ℚ), (1176466977/2500000000:ℚ)]⟩,
  ⟨![(49/100:ℚ), (113/250:ℚ), (41/750:ℚ), (1/300:ℚ)],![(579693307/10000000000:ℚ), (454033659/1000000000:ℚ), (4879970103/10000000000:ℚ)]⟩]

private theorem cover : ∀ t ∈ boxWeightPatterns low high,
    let f := fun i => t i (Finset.mem_univ i)
    let w := optionWeight 1 f
    WeightOptionPins low high f w → rationalSortedWeightBox low high 1 w →
      ∃ j, (profiles j).weights=w := by decide +kernel

private theorem validCharts {q : ℝ} (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ))
    (main : Fin 3) (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    ∃ h,(List.ofFn profiles).Forall (fun p => RayBudget q (fun i => (p.weights i:ℝ))
      (fun j => (p.coefficients j:ℝ)) (rayPoint main x y) h) := by
  fin_cases main
  · obtain ⟨h,H⟩ := HlawkaCommonThinTightChart0.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one
  · obtain ⟨h,H⟩ := HlawkaCommonThinTightChart1.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one
  · obtain ⟨h,H⟩ := HlawkaCommonThinTightChart2.verified x y band hx hy
    refine ⟨h,List.forall_iff_forall_mem.mpr ?_⟩
    intro r hr
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    have one := H j
    fin_cases j <;> exact one

theorem budget {q : ℝ} (band : ((11/7:ℚ):ℝ)≤q ∧ q≤((301994/190537:ℚ):ℝ)) (w : Fin 4 → ℝ)
    (hw : w∈sortedWeightBox (fun i => (low i:ℝ)) (fun i => (high i:ℝ)) ((1:ℚ):ℝ)) :
    ScalarBudget q w 1 := by
  obtain ⟨μ,hμ,hs,hMix⟩ := sortedWeightBox_profile_mix (fun i => (profiles i).weights)
    (boxWeightPatterns_complete (fun i => (profiles i).weights) cover) hw
  have hq : 0<q := (show (0:ℝ)<((11/7:ℚ):ℝ) by norm_num).trans_le band.1
  have hn : ∀ i j,0≤(profiles i).coefficients j := by decide +kernel
  have limit : ∀ i,(∑ j,(profiles i).coefficients j)≤1 := by decide +kernel
  have limit' (i : Fin 10) : (∑ j,((profiles i).coefficients j:ℝ))≤1 := by
    have cast : ((∑ j,(profiles i).coefficients j : ℚ):ℝ)≤((1:ℚ):ℝ) :=
      Rat.cast_le.mpr (limit i)
    simpa only [Rat.cast_sum,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one] using cast
  have H := combined_profile_mix hq profiles μ hμ hs hn limit' (validCharts band)
  exact (funext hMix).symm ▸ H

end HlawkaCommonThinTight
end
end

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

open HlawkaSchatten.Threshold
open scoped BigOperators

private theorem boxThinTight {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (h0l : (12/25:ℝ) ≤ w 0) (h0r : w 0 ≤ (49/100:ℝ))
    (h1l : (0:ℝ) ≤ w 1) (h1r : w 1 ≤ (113/250:ℝ))
    (h2l : (0:ℝ) ≤ w 2) (h2r : w 2 ≤ (1/2:ℝ))
    (h3l : (1/300:ℝ) ≤ w 3) (h3r : w 3 ≤ (7/200:ℝ)) : ScalarBudget q w 1 := by
  have bounds : ((11/7:ℚ):ℝ) ≤ q ∧ q ≤ ((301994/190537:ℚ):ℝ) := by
    push_cast
    exact band
  have inside : w ∈ sortedWeightBox (fun i => (HlawkaCommonThinTight.low i:ℝ))
      (fun i => (HlawkaCommonThinTight.high i:ℝ)) ((1:ℚ):ℝ) := by
    refine ⟨by simpa using total,?_,order⟩
    intro i
    fin_cases i
    · change ((12/25:ℚ):ℝ) ≤ w 0 ∧ w 0 ≤ ((49/100:ℚ):ℝ)
      push_cast
      exact ⟨h0l,h0r⟩
    · change ((0:ℚ):ℝ) ≤ w 1 ∧ w 1 ≤ ((113/250:ℚ):ℝ)
      push_cast
      exact ⟨h1l,h1r⟩
    · change ((0:ℚ):ℝ) ≤ w 2 ∧ w 2 ≤ ((1/2:ℚ):ℝ)
      push_cast
      exact ⟨h2l,h2r⟩
    · change ((1/300:ℚ):ℝ) ≤ w 3 ∧ w 3 ≤ ((7/200:ℚ):ℝ)
      push_cast
      exact ⟨h3l,h3r⟩
  exact HlawkaCommonThinTight.budget bounds w inside

theorem solution {q : ℝ}
    (band : (11/7:ℝ) ≤ q ∧ q ≤ 301994/190537)
    (w : Fin 4 → ℝ) (order : Antitone w) (total : (∑ i,w i)=1)
    (low : 12/25 ≤ w 0) (cap : w 0 ≤ 99/200)
    (floor : (1-2*w 0)/6 ≤ w 3)
    (pair : w 0+w 1 ≤ 233/250) :
    ScalarBudget q w 1 := by
  have h10 : w 1 ≤ w 0 := order (by decide)
  have h21 : w 2 ≤ w 1 := order (by decide)
  have h32 : w 3 ≤ w 2 := order (by decide)
  have sum : w 0+w 1+w 2+w 3=1 := by simpa only [Fin.sum_univ_four] using total
  have quarter : w 3 ≤ 1/4 := by linarith only [sum,h10,h21,h32]
  have y : w 1 ≤ 1/2 := by linarith only [h10,cap]
  have z : w 2 ≤ 1/2 := h21.trans y
  have pos : 0 ≤ w 2 := by linarith only [floor,cap,h32]
  have posY := pos.trans h21
  rcases le_total (w 0) (49/100) with mid | edge
  · rcases le_total (w 3) (7/200) with thin | thick
    · exact boxThinTight band w order total low mid posY (by linarith only [pair,low])
        pos z (by linarith only [floor,mid]) thin
    · exact boxRight2 band w order total (by linarith only [low]) mid posY y pos z thick quarter
  · exact HlawkaSchatten.Threshold.uniform_scalar_budget_049_to_0495 band w order total edge cap
      (by linarith only [pair,edge]) (by linarith only [floor,cap])

#print axioms solution

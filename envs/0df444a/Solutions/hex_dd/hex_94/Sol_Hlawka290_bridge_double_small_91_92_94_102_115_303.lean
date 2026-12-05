-- Prove2me | solution 1 for Hlawka290.bridge_double_small_91_92_94_102_115_303
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T02:13:43.48177+00:00
-- url     : https://prove2.me/submissions/1cddbcdb-09e4-49e6-aed9-c38a906e99e7

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module

set_option Elab.async false

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP31D10N64 : supportGrid310SharedP31D10N64.Valid (31/21:ℚ) (31/21:ℚ) := by
  decide +kernel

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay47_model : ClippedChartReplay 64 22 7 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,2,1],![2,1,0]],![![true,true,true],![false,true,false],![true,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 52992996374508720570374400917623370268569708649591217851012039864715128206367091948877022147977190005390486250640863568130413526117246503619867346361117447717598513402034935963516261210402494755676840249205580112231904618691058859272449570562013190651537496893237132347218209613456519734242429763926904079849951184221472235721601218721405390134588687591881272338295774545079488761925481231898455351585556237534025433183115134145446609967261883461856299268389156260137392911328158840587079709335392383904535417089828221681627005726365167797142163283837138844554285253108 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay47_tree : ClippedChartTree 22 7 0 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2935627215804727847557466818259794614654819000755578058743301361425324619310121707350007983268089073350985055829843860335127633888210299187273972194243744290150021521572091852554683972169438026004509886048833868642479864338456756759081788397768834 (-845289780842072079/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 2963661970845172810287803969880703486865978236282043250204662903203566857730067567768682677129469659387336356951439053805618877560295613673078864881559324927826353047927592613949699307724834144056411745788575058695268530411982692620953154658152578 (-853362135913953483/250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1686801074024420823587958744929935997341770874414929351199220942628258772540112261445626559462269415667728211771282175290963370554558345120490587132610805604284904221169679350494630378567721167933646171605401466902942865399560113482886750438342786 (-886586751402236904933/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1630952311686963018829211277022634160977951153148901490190927056709440780858576557399471936714696130218453601801690552705671903928904911636976595495723215313033039442351381794705549066402793520653060009053594678278252984038467643795141129440624770 (-355354270287330303/100000000000000000:ℚ) true)))))
  (.leaf (decodeClippedLeaf 16 2903227750426267370948955880029488540824100142641417207510365452685657689535718790876957433630446729068360360420573815592472500361638742801258093337840594964505401340371090754057215915463413536591013881165908418992637135665428262735678040936317057 (-13061884551752418807/3906250000000000000:ℚ) true))

private theorem localReplay47_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay47_model.capPower j) (localReplay47_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay47_support_checked : ∀ j,((localReplay47_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay47_tree_checked : localReplay47_tree.check localReplay47_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall303CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay47_model.core.parameters p X localReplay47_model.core.orders localReplay47_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay47_model.core.signs i (localReplay47_model.core.orders i 0))
    (bank : ∀ j,(localReplay47_model.bank j).eval (chartPoint p X)≤(localReplay47_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay47_model.core.orders localReplay47_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay47_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay47_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay47_model,asRow,Row.eval]
    simp
  exact localReplay47_tree.sound ⟨hCore,localReplay47_cap_checked,bank⟩ ranges localReplay47_tree_checked

theorem exclude300DoubleSmall303CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay47_model.core.parameters.k:ℝ) (localReplay47_model.core.parameters.A:ℝ)
      (localReplay47_model.core.parameters.d:ℝ) X localReplay47_model.core.orders localReplay47_model.core.signs) : False := by
  have hA : (localReplay47_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay47_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay47_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay47_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay47_model.core.parameters.firstTail:ℝ)+(localReplay47_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay47_model.core.signs i (localReplay47_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall303CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay48_model : ClippedChartReplay 64 14 4 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 102822585559994310348556800764448517138327669259007948160208114048045731686156127645646089881163201401575020075073658428743887615117865370244427925777817858274876231958590145187685895211801516680221963178836744624274292822120824011531406312149145837941579603340513139550835190056944031272382321028027995380911035896315365241357436464015903308965032331695688251985 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay48_tree : ClippedChartTree 14 4 0 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 15 343907115130673478599371268292206248484871560549074174659083582465351489517768888230022809541643763874737178388047612099217075282831848579426915298445933880031603776730239824263061787497036346318126809560809941133577126490988585216 (-444339693239769534189/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2067044597059394601727458588674127237556771270308800098701673053871077260348370457214919706466845939035300002088754263503489501031671695638598573777496912173893381240355766250433483828034522611017379396871059552296531213892937854321680106776764544 (-1717863318654736675929/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 654100569562469021313908457957161418965153594562549254919987675417857559759542899722857684446831236862311025004649737473920493480169458813362612188735871806772397307701396253087711272760432245467300882404672731555421310475182978268527929961803906 (-1760751273980988310773/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1622668475866022135062900907721551027440523100684864815047458028338188667099572262112230726495271790538914213648543576971881284732916973119181765984442517005597973204360324314707158329007295091266039785018809904315876365969676983873761547146272896 (-1722831060970695313449/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2956865597134460027548441706407991186326732424626517067793031454304946505415913543333930801345938061259917341906332694750801808852402471412553164311877526659248827200100111797690423784481063590391823981085281180431062168464470989448400728769822979 (-851405192921264633907/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2998283031094764416118666460338051084655036541673549056222523387581753370847611331193644051527609855817296746021792238705318050200306504234065320640265305999624763740459963358104949578206099146732276355804852365361831713020063127396075680113561730 (-863331001448761221/250000000000000000:ℚ) true))

private theorem localReplay48_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay48_model.capPower j) (localReplay48_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay48_support_checked : ∀ j,((localReplay48_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay48_tree_checked : localReplay48_tree.check localReplay48_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall91CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay48_model.core.parameters p X localReplay48_model.core.orders localReplay48_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay48_model.core.signs i (localReplay48_model.core.orders i 0))
    (bank : ∀ j,(localReplay48_model.bank j).eval (chartPoint p X)≤(localReplay48_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay48_model.core.orders localReplay48_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay48_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay48_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay48_model,asRow,Row.eval]
    simp
  exact localReplay48_tree.sound ⟨hCore,localReplay48_cap_checked,bank⟩ ranges localReplay48_tree_checked

theorem exclude300DoubleSmall91CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay48_model.core.parameters.k:ℝ) (localReplay48_model.core.parameters.A:ℝ)
      (localReplay48_model.core.parameters.d:ℝ) X localReplay48_model.core.orders localReplay48_model.core.signs) : False := by
  have hA : (localReplay48_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay48_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay48_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay48_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay48_model.core.parameters.firstTail:ℝ)+(localReplay48_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay48_model.core.signs i (localReplay48_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall91CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay49_model : ClippedChartReplay 64 16 5 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,0,2]],![![true,true,true],![true,false,false],![false,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 522701049455238791429857231143437024124519828061459706694884693119280129357119939366229691245577317685951021402907120116581738506562790679906398378782305428524162632260918525419698454717864314650733901440313408805630989197082717892507868903977193939034647991497118889492524895190118314499519584890200312077416343590544067978730046056646298119536051863302995632693851323627330643669301019395121364762412879727776297 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay49_tree : ClippedChartTree 16 5 0 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 15 327466003356000765246985392413714482841071417643817083544080310400693637942467329483819817225816461075074775940970674299438757067371447816028349921014500382697739231525852439175539269243934576973168716072867698223262581995012235520 (-71094741813038789397/20000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2587868331613822897381952335167394611170083012789311291808679200074096907549830942971776017019451875161371944205505620093052864869760838087721789871897372541067817992869410831122931861579151325352824198413778537456280009869826989163492050662137984 (-214726684416568912803/62500000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 614382984390853808557931147817134285896519131044542232403498712539018030640328933522919790204927856240923704767667341876549146500882251355742976961924882939727726962394403938706869125486035778584192069527141342022845709382749791415838344017502336 (-886871146537606420149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1266863355962209459568327652617641552947705154245348827287737395851725625027830938412109438382190133580695210029946570376058478265590351850438125535104111548602704756378975235537887686329327770565670506212507007440512843176449460171060517044002944 (-861267378032877339903/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2959378396698400610671748139087349872703825090415215931726006435038722964348371003461253964055838813117894254760849728129504711446979212070827863211111746620500203933235919170785543894655278099473745627929866318602059570490536400745496580779425922 (-17042575037497086609/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1886885838888022788880926161132866342119164947989481390007768975844045336552806720622882290793376863744673674878740344999092237360470951382794951985099793040967232916733958416301267008540284380332569805121561601203754555220137881109586915021336706 (-55355395294392940137/15625000000000000000:ℚ) true))

private theorem localReplay49_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay49_model.capPower j) (localReplay49_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay49_support_checked : ∀ j,((localReplay49_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay49_tree_checked : localReplay49_tree.check localReplay49_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall92CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay49_model.core.parameters p X localReplay49_model.core.orders localReplay49_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay49_model.core.signs i (localReplay49_model.core.orders i 0))
    (bank : ∀ j,(localReplay49_model.bank j).eval (chartPoint p X)≤(localReplay49_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay49_model.core.orders localReplay49_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay49_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay49_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay49_model,asRow,Row.eval]
    simp
  exact localReplay49_tree.sound ⟨hCore,localReplay49_cap_checked,bank⟩ ranges localReplay49_tree_checked

theorem exclude300DoubleSmall92CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay49_model.core.parameters.k:ℝ) (localReplay49_model.core.parameters.A:ℝ)
      (localReplay49_model.core.parameters.d:ℝ) X localReplay49_model.core.orders localReplay49_model.core.signs) : False := by
  have hA : (localReplay49_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay49_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay49_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay49_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay49_model.core.parameters.firstTail:ℝ)+(localReplay49_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay49_model.core.signs i (localReplay49_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall92CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay50_model : ClippedChartReplay 64 18 4 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![true,false,false],![false,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 6486080464495104534912347506860587640186701256224631169968132036828300199300316030321457943030431375839083640989176084367014089020435777221169277658046004338307274588505643511245683984359118742996374154370134487863514071716540500494723983564419159436557033597892389557764510614541035726278771173536001151057752182400770676655235417164649878985890933751820597619106722899757718337389854470419527116026549200624543854037008693398887927936554611436661996239685258881953 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay50_tree : ClippedChartTree 18 4 0 :=
  .split 1 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 15 199612094584744322190821247700136582529665764189426164058165638249930051567835492213347410210611320029384634467386145654338535727126923196651416658179519744516326694204643202670324307549375976557279855749816874197913931540472770816 (-1777602845512189785543/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1583418745675825775500148859329072740065840794491764778098297422444165748159094616798055807304838247792887331768903416301134983185486906319825379924089944076933302044947764445106032091109701479830093616495007147197430792495143751631273272506114176 (-1718570794771791488091/500000000000000000000:ℚ) true)))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1485208400209458852882010834906481293609294516298861058138054572008137832530440893962212119366362469006993490799998497469317890511941429108869636099869763975552910921754550793478850092121025444746035834153902098834057964140893944554338773629706370 (-1758921755858185690887/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1580175485968308355218235850667199785029226269502074281648101815280513362882939434632976344573369186743805128995029336271890073003461552278155567471370042355649620664428505351326403177899472761499668865163508450808910869666055055359969739840057472 (-1723878253559111034561/500000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2971581071486022213004352752916292174337896902716671155545534666601594276449034706190280492951751646013861164546182528908970867853987210588740547598998838259436007528384511562642240914187447772615642849063917029652762469578926307549178665657827587 (-3422569598114495631/1000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2976861800306754805581093667168031095563702521305902616306612964326802433248926875320002734075536676465985185653028729192860260703944288014080599439296167864661902632740261850745830389173681051078593713842126044463146702017726574823172330342936706 (-428581466555707509/125000000000000000:ℚ) true))

private theorem localReplay50_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay50_model.capPower j) (localReplay50_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay50_support_checked : ∀ j,((localReplay50_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay50_tree_checked : localReplay50_tree.check localReplay50_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall94CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay50_model.core.parameters p X localReplay50_model.core.orders localReplay50_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay50_model.core.signs i (localReplay50_model.core.orders i 0))
    (bank : ∀ j,(localReplay50_model.bank j).eval (chartPoint p X)≤(localReplay50_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay50_model.core.orders localReplay50_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay50_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay50_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay50_model,asRow,Row.eval]
    simp
  exact localReplay50_tree.sound ⟨hCore,localReplay50_cap_checked,bank⟩ ranges localReplay50_tree_checked

theorem exclude300DoubleSmall94CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay50_model.core.parameters.k:ℝ) (localReplay50_model.core.parameters.A:ℝ)
      (localReplay50_model.core.parameters.d:ℝ) X localReplay50_model.core.orders localReplay50_model.core.signs) : False := by
  have hA : (localReplay50_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay50_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay50_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay50_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay50_model.core.parameters.firstTail:ℝ)+(localReplay50_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay50_model.core.signs i (localReplay50_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall94CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay51_model : ClippedChartReplay 64 20 7 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![2,1,0]],![![true,true,true],![true,false,false],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 23358833968765329725253941172620332987382215925933644720144230101069729350623662139049482230553988998692243223474181427457960813605216447654369944307997122918747484276760664667883429789030849642296770715941303951727720200898006971302840896744637827585746670579792106353480961685313291079199321152029798774958139015142349291217172326279856221317293687203000761731677353906465711721178458716890126516726798506898522023715044670748179833037982379378785481071375116653593749313141299244752513381701941418815682674238383925 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(526921343293/625000000000:ℚ),(2084234503131/5000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(-1312061052971/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay51_tree : ClippedChartTree 20 7 0 :=
  .split 1 true
  (.split 0 true
  (.split 2 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 15 263211516126335259814408687513755353039108771695270611381195856022786819612966464860150803920486948823415665556571874984982601910420378749441889890484015376570180713203278040684959978712346679605065289648923774685776049837985104128 (-354172152560457167373/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3024346372039968996992408452671762295822842562128571425249829535331139937148216499686723000063827668484227996107308121460491256643274217701467443147583841933575738611330567826926158118638313617559292740467174199167685538915638960875380920205885570 (-870835748869625139/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3021603421790368639590045912809841480483965396038939850692517769304424318000312533898567262629480291365147885571893887032318838557696624219374550583734475329688076613667085229118520917984485871652482152862658100458094905940909974324151294543806593 (-1740091812534284365029/500000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 15 435772392950428673606322474979971776179794294683571987454693322149444065777253531096723060751911086758514294340325332269058250573164945366026470282053279378630376410477177126805996528095475731827220310069467464781290102824598503554 (-420013195715144942847/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2865579177201766317089571779464614207727751843856201551774708457852611226619654398370111851755195343757249279350033728165648547620798345132314876176805130123229335408270116568580891346828909170305868206215788832377195141854183653531917251107205249 (-330048004847109409971/100000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2939498284699259978504234248483057555135179273008446433434162537709568026609325565145102506169608968572683142461064933080172215242601350060250676533203975938394205708685575926302167422894024136779839584954146277266425895552637681233261640424960262 (-212860892785842267/62500000000000000:ℚ) true))

private theorem localReplay51_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay51_model.capPower j) (localReplay51_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay51_support_checked : ∀ j,((localReplay51_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay51_tree_checked : localReplay51_tree.check localReplay51_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall102CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay51_model.core.parameters p X localReplay51_model.core.orders localReplay51_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay51_model.core.signs i (localReplay51_model.core.orders i 0))
    (bank : ∀ j,(localReplay51_model.bank j).eval (chartPoint p X)≤(localReplay51_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay51_model.core.orders localReplay51_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay51_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay51_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay51_model,asRow,Row.eval]
    simp
  exact localReplay51_tree.sound ⟨hCore,localReplay51_cap_checked,bank⟩ ranges localReplay51_tree_checked

theorem exclude300DoubleSmall102CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay51_model.core.parameters.k:ℝ) (localReplay51_model.core.parameters.A:ℝ)
      (localReplay51_model.core.parameters.d:ℝ) X localReplay51_model.core.orders localReplay51_model.core.signs) : False := by
  have hA : (localReplay51_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay51_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay51_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay51_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay51_model.core.parameters.firstTail:ℝ)+(localReplay51_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay51_model.core.signs i (localReplay51_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall102CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def localReplay52_model : ClippedChartReplay 64 21 8 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![0,1,2],![1,2,0]],![![true,true,true],![false,true,true],![false,true,false]],
    (fun j => decodeChartSupport supportGrid310SharedP31D10N64 (by decide) (31/21:ℚ) 3398970980907065545844781846079469191209917214581149564569314472923815292911152079219522096196904018771414786627058210530231871935745833094474271821429157349630773338228868735995228188870932788861104252722003017660574273372162186322935194203492626056046904431828470061139906389754089257816918182909194074058409536380004878757964710478338097851816423775628620259947686396454361696245302967289618276789486888656569873375361487380240047369075390571450122339363186194783676905700054852742940894140902453711535681554105752389585939411868943183946196 j.val),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(128598727171/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(2084234503131/5000000000000:ℚ),(1566087749783/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay52_tree : ClippedChartTree 21 8 0 :=
  .split 1 true
  (.split 0 true
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 2384404550436359386750127662428036403414517647531443600964062985783112184052320202014786892752633541128979801593700582555952670300367505684396449632987551025683488343194141148931893660619011340635990623685776546581352270306478193007018252304306432 (-71015916279534250581/20000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1827189788504381570998571193797593805643945438001848785688949623962441874488916686454858588248837612908572698186887752002485190743599188578984292183704376238076548679070027602421716878284655502097202057714950762786617120827663114370013661121458306 (-1756514426852512839273/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1358798735190197697386414681974201710632385777707411279835241401958630967963247351038047147820606741780673254232838501919517810595981168640967432774046920076058987646821571453123966734325673286663220282885753036408870163490742469181504079014805634 (-8869743717662031597/2500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 2961652814746366243228867425024355299852884304807769101143678082526622630765741626215020132005681076222617544566915750429308306374987521126232526560556503583471532142655938540671248271372484491714294828453421718347629643882609935470595462853283970 (-17055672897495157119/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2552121028098360170956469063832909299950223543966256810717713083841484204604659486294834484815106444397579721794336553779840620075916595614650222781196101761033344964251137835443785141535520407772483034136867731585413021487556671061912829114167425 (-35217977670452536611/10000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2276155769710605369816615584571574046922643887015556574461534773870640933851298068118653317213942982922287365366315881974547215890956186689033589031327801000627354793345167228902688431228147180994384419522628512079006721088322325262924362840719490 (-69199288187877528093/20000000000000000000:ℚ) true))

private theorem localReplay52_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay52_model.capPower j) (localReplay52_model.caps j) (3:ℚ) := by
  decide +kernel

private theorem localReplay52_support_checked : ∀ j,((localReplay52_model.core.support j).witness).Valid supportGrid310SharedP31D10N64 (31/21:ℚ) := by
  decide +kernel

private theorem localReplay52_tree_checked : localReplay52_tree.check localReplay52_model (tailRatioRanges (1:ℚ))=true := by
  decide +kernel

theorem numeric300DoubleSmall115CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay52_model.core.parameters p X localReplay52_model.core.orders localReplay52_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay52_model.core.signs i (localReplay52_model.core.orders i 0))
    (bank : ∀ j,(localReplay52_model.bank j).eval (chartPoint p X)≤(localReplay52_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay52_model.core.orders localReplay52_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay52_model.core p (3:ℚ) (31/10:ℚ) (31/21:ℚ) supportGrid310SharedP31D10N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP31D10N64,localReplay52_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay52_model,asRow,Row.eval]
    simp
  exact localReplay52_tree.sound ⟨hCore,localReplay52_cap_checked,bank⟩ ranges localReplay52_tree_checked

theorem exclude300DoubleSmall115CompactWideDirectCell0 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(31/10 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (localReplay52_model.core.parameters.k:ℝ) (localReplay52_model.core.parameters.A:ℝ)
      (localReplay52_model.core.parameters.d:ℝ) X localReplay52_model.core.orders localReplay52_model.core.signs) : False := by
  have hA : (localReplay52_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<localReplay52_model.core.parameters.k := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<localReplay52_model.core.parameters.d := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay52_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay52_model.core.parameters.firstTail:ℝ)+(localReplay52_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X localReplay52_model.core.signs i (localReplay52_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA X ordered.raw i)).trans_le (ordered.main i)
  apply numeric300DoubleSmall115CompactWideDirectCell0 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

private theorem bridgeWideChart {p : ℝ} (ha : 3 ≤ p) {X : Matrix3}
    {orders : Fin 3 → Fin 3 → Fin 3} {signs : Fin 3 → Fin 3 → Bool}
    (chart : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000) X orders signs) :
    OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) X orders signs := by
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) ha
  have k : (27331/25000:ℝ) ≤ lower300K p := by
    unfold lower300K
    linarith only [inv]
  have cap : 3*lower300Q p ≤ (2525301/1000000:ℝ) := by
    unfold lower300Q
    linarith only [inv]
  exact ⟨rawFrame_weaken_cap (rawFrame_weaken_k (by linarith only [ha]) chart.raw k) cap,
    chart.permutation,chart.main,chart.ordered⟩

theorem solution (p : ℝ) (ha : 3 ≤ p) (hb : p ≤ 31/10) (j : Fin 6) :
    Lower300Adverse p ((![91,92,94,102,115,303] : Fin 6 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (91 : Fin 409)).1 (representativePattern (91 : Fin 409)).2 at fixed
    have pattern : representativePattern (91 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall91CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (92 : Fin 409)).1 (representativePattern (92 : Fin 409)).2 at fixed
    have pattern : representativePattern (92 : Fin 409) = (![![0,1,2],![0,1,2],![1,0,2]], ![![true,true,true],![true,false,false],![false,false,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall92CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (94 : Fin 409)).1 (representativePattern (94 : Fin 409)).2 at fixed
    have pattern : representativePattern (94 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![true,false,false],![false,false,true]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall94CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (102 : Fin 409)).1 (representativePattern (102 : Fin 409)).2 at fixed
    have pattern : representativePattern (102 : Fin 409) = (![![0,1,2],![0,1,2],![2,1,0]], ![![true,true,true],![true,false,false],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall102CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (115 : Fin 409)).1 (representativePattern (115 : Fin 409)).2 at fixed
    have pattern : representativePattern (115 : Fin 409) = (![![0,1,2],![0,1,2],![1,2,0]], ![![true,true,true],![false,true,true],![false,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall115CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,true],![false,true,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed
  · have fixed := bridgeWideChart ha chart
    change OrderedChart p (27331/25000) (2525301/1000000) (693361/1000000) (pairOrbitRow P)
      (representativePattern (303 : Fin 409)).1 (representativePattern (303 : Fin 409)).2 at fixed
    have pattern : representativePattern (303 : Fin 409) = (![![0,1,2],![0,2,1],![2,1,0]], ![![true,true,true],![false,true,false],![true,true,false]]) := by decide +kernel
    rw [pattern] at fixed
    apply HlawkaSchatten.MiddlePrimal.exclude300DoubleSmall303CompactWideDirectCell0 p ha hb (pairOrbitRow P)
    change OrderedChart p ((27331/25000:ℚ):ℝ) ((2525301/1000000:ℚ):ℝ) ((693361/1000000:ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]]
    simp only [Rat.cast_div,Rat.cast_ofNat]
    exact fixed

#print axioms solution

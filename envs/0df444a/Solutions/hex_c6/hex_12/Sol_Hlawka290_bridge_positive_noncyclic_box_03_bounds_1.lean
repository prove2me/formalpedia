-- Prove2me | solution 1 for Hlawka290.bridge_positive_noncyclic_box_03_bounds_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T15:36:15.945393+00:00
-- url     : https://prove2.me/submissions/9ae929d4-c148-450b-975c-2211c9b14a3e

import Definitions.hex_21.hex_c7.Def_Hlawka300BridgePositiveNoncyclicReplayCommon00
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
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP76D25N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10233732492735, 10233732492738), (10469234390225, 10469234390228), (10706491973108, 10706491973111),
  (10945491832356, 10945491832359), (11186220857770, 11186220857773), (11428666227073, 11428666227076), (11672815395551, 11672815395554),
  (11918656086201, 11918656086204), (12166176280369, 12166176280372), (12415364208838, 12415364208841), (12666208343334, 12666208343337),
  (12918697388440, 12918697388443), (13172820273877, 13172820273880), (13428566147146, 13428566147149), (13685924366490, 13685924366493),
  (13944884494185, 13944884494188), (14205436290115, 14205436290118), (14467569705627, 14467569705630), (14731274877659, 14731274877662),
  (14996542123106, 14996542123109), (15263361933427, 15263361933430), (15531724969479, 15531724969482), (15801622056553, 15801622056556),
  (16073044179621, 16073044179624), (16345982478767, 16345982478770), (16620428244801, 16620428244804), (16896372915043, 16896372915046),
  (17173808069270, 17173808069273), (17452725425824, 17452725425827), (17733116837854, 17733116837857), (18014974289715, 18014974289718),
  (18298289893488, 18298289893491), (18583055885632, 18583055885635), (18869264623759, 18869264623762), (19156908583523, 19156908583526),
  (19445980355619, 19445980355622), (19736472642889, 19736472642892), (20028378257528, 20028378257531), (20321690118386, 20321690118389),
  (20616401248362, 20616401248365), (20912504771892, 20912504771895), (21209993912510, 21209993912513), (21508861990497, 21508861990500),
  (21809102420611, 21809102420614), (22110708709880, 22110708709883), (22413674455477, 22413674455480), (22717993342658, 22717993342661),
  (23023659142762, 23023659142765), (23330665711284, 23330665711287), (23639006985995, 23639006985998), (23948676985131, 23948676985134),
  (24259669805633, 24259669805636), (24571979621438, 24571979621441), (24885600681825, 24885600681828), (25200527309809, 25200527309812),
  (25516753900584, 25516753900587), (25834274920007, 25834274920010), (26153084903132, 26153084903135), (26473178452784, 26473178452787),
  (26794550238169, 26794550238172), (27117194993534, 27117194993537), (27441107516853, 27441107516856), (27766282668557, 27766282668560),
  (28092715370299, 28092715370302)
]

def supportGrid310SharedP76D25N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP76D25N64[i.val]!⟩

theorem supportGridValid310SharedP76D25N64 : supportGrid310SharedP76D25N64.Valid (76/51:ℚ) (76/51:ℚ) := by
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

private def p465_supportWords : Array ℕ := #[1022249922683067308192746369336757111337592559887474224842978278164243538440477726272519104999726902659851564317116040466527178538540571594408954342466965512161573860459583338711395159107930379058182086127327489328353266868615566787285379912914661882424780112183795691595222250741307657470557760948754688462163827119482778587280055878360453062947145946987461650425810692454561621863904145677696523786783702960881185,
  133763353983014862210539338093041917053905782323081645266035351171185915807153135084037952446669000567054540120437727493979681471912876345609236603681246036170071257740407392952240645233820200881376600908601788657690068476597335547407530157752142208602314393328408576778897320730085241]

private def p465_model : ClippedChartReplay 64 27 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p465_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p465_tree : ScopedClippedTree 27 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141514898369337483040750365866009580961335896489161776959253977137761055834611526640753554331836770444290949495540579349907435572078677406793298894580653312062311093263357962126225571873722768386345163041750937973594461895426762058989660704465152 (-452286718838158962237/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3093631548116719110166594254303416663976744079128196744074832014928230213465450179791108529399646523912011772243817943419517548535289632680063898013501286540957264885673969780514630544057462437400754694327248761365066456838117664546257408502272128 (-1781571625183643677/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645813794958465425889627172424470334194739796360624189911864409729911044660515823467280808206974184068929590531116427542034259175303841485056 (-180485917479175503989/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645811527011005906950423496007372518914880847770024197698037957767547305213426990574717854382796041218687236969091406682077169028496618311808 (-1804859170868813973/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602868459949735145545532476408507350936801739898224166763723682183600923966904228702154970895711751232752991464396617574563968 (-177969529468575133/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602883071179622490114123529243802237408626907387474622605837197864420084581715718293362019082233539717127695646914043124957312 (-889847653780586897/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089468050323601958354396176813586200482293960400987403060412566088939900163269465184917137133768871275590886603134131980725123787088453536869678936873990247827830344879838887369378257045233805222142190363145845778803326465982805093830737679351938 (-1779173976227349767/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087293886914512548984713362493746509743167457543826762076962964851981319696356792746626807646915843056474064503773754883063509456155304737855645454346995544224679575250913166223608084491008427245670894518845507530355940422413960598362079122096258 (-1777921905907658877/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141180247394987772662189440949749341873294197747772703368079168901568806057108005431093121534950800873834547056643984243263447173977365100566547728654019826797575618020922000291954102623537224728181752792639602911243648061141695973822937434616069 (-1808954165437354781/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113069956253545114099884047696676585316919832349056331257324251487502368685349265608923268842672715509644282073902329695751416199676681884706018271453770351936276062105905006889384345385545842446901520727605826102759244742676360633662305385894018 (-896382976626954711/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645811527011005906935292156251111066270695602224999891649329158160040752863442794055057525190161271432725064534533401033147211172089902813312 (-451214799495412011/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602867956364083591840262969027355068069494763847329644794838355168871186405052496643605328116750004467481826668783953157763200 (-1779695307184572187/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137341346460708030328013265295386494043926409416945801137743262793641731166137624905761141900148055060027189972756369050495605767385076192603647268934346672446800321346752265374446417417795850255403162162787805361811457661151240968681805967229192 (-903371692046801409/250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132347159932069205121261343840283195477513519606541475155529624979039070655503655200149482458768212430603761055742037380558506390617905123464596731683575884660267891027888547400581745368550491894859750547778033991016589095313332032624453164695816 (-901933669943847293/250000000000000000:ℚ) true))

private theorem p465_cap_checked : ∀ j,ClippedCapPowers.Valid (p465_model.capPower j) (p465_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem p465_support_checked : ∀ j,((p465_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 27,((p465_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p465_packedTree0 : ScopedClippedTree 27 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141514898369337483040750365866009580961335896489161776959253977137761055834611526640753554331836770444290949495540579349907435572078677406793298894580653312062311093263357962126225571873722768386345163041750937973594461895426762058989660704465152 (-452286718838158962237/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3093631548116719110166594254303416663976744079128196744074832014928230213465450179791108529399646523912011772243817943419517548535289632680063898013501286540957264885673969780514630544057462437400754694327248761365066456838117664546257408502272128 (-1781571625183643677/500000000000000000:ℚ) true))

private theorem p465_packedTree0OK : p465_packedTree0.check p465_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p465_packedTree1 : ScopedClippedTree 27 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645813794958465425889627172424470334194739796360624189911864409729911044660515823467280808206974184068929590531116427542034259175303841485056 (-180485917479175503989/50000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645811527011005906950423496007372518914880847770024197698037957767547305213426990574717854382796041218687236969091406682077169028496618311808 (-1804859170868813973/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602868459949735145545532476408507350936801739898224166763723682183600923966904228702154970895711751232752991464396617574563968 (-177969529468575133/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602883071179622490114123529243802237408626907387474622605837197864420084581715718293362019082233539717127695646914043124957312 (-889847653780586897/250000000000000000:ℚ) true)))

private theorem p465_packedTree1OK : p465_packedTree1.check p465_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p465_packedTree2 : ScopedClippedTree 27 10 :=
  .split 1 false p465_packedTree0 p465_packedTree1

private theorem p465_packedTree2OK : p465_packedTree2.check p465_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p465_packedTree0OK,p465_packedTree1OK⟩

private def p465_packedTree3 : ScopedClippedTree 27 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3089468050323601958354396176813586200482293960400987403060412566088939900163269465184917137133768871275590886603134131980725123787088453536869678936873990247827830344879838887369378257045233805222142190363145845778803326465982805093830737679351938 (-1779173976227349767/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3087293886914512548984713362493746509743167457543826762076962964851981319696356792746626807646915843056474064503773754883063509456155304737855645454346995544224679575250913166223608084491008427245670894518845507530355940422413960598362079122096258 (-1777921905907658877/500000000000000000:ℚ) true))

private theorem p465_packedTree3OK : p465_packedTree3.check p465_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p465_packedTree4 : ScopedClippedTree 27 10 :=
  .split 0 true p465_packedTree2 p465_packedTree3

private theorem p465_packedTree4OK : p465_packedTree4.check p465_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p465_packedTree2OK,p465_packedTree3OK⟩

private def p465_packedTree5 : ScopedClippedTree 27 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141180247394987772662189440949749341873294197747772703368079168901568806057108005431093121534950800873834547056643984243263447173977365100566547728654019826797575618020922000291954102623537224728181752792639602911243648061141695973822937434616069 (-1808954165437354781/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113069956253545114099884047696676585316919832349056331257324251487502368685349265608923268842672715509644282073902329695751416199676681884706018271453770351936276062105905006889384345385545842446901520727605826102759244742676360633662305385894018 (-896382976626954711/250000000000000000:ℚ) true))

private theorem p465_packedTree5OK : p465_packedTree5.check p465_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p465_packedTree6 : ScopedClippedTree 27 10 :=
  .split 2 true p465_packedTree4 p465_packedTree5

private theorem p465_packedTree6OK : p465_packedTree6.check p465_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p465_packedTree4OK,p465_packedTree5OK⟩

private def p465_packedTree7 : ScopedClippedTree 27 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134069461175605779541837606428977173599211548192675279535348749284393730997484403696072745998041231149042645811527011005906935292156251111066270695602224999891649329158160040752863442794055057525190161271432725064534533401033147211172089902813312 (-451214799495412011/125000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3090373311423659133652154709577675066736651544499458927670336407976459241072182099530760282338044022321713602010874733022602867956364083591840262969027355068069494763847329644794838355168871186405052496643605328116750004467481826668783953157763200 (-1779695307184572187/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137341346460708030328013265295386494043926409416945801137743262793641731166137624905761141900148055060027189972756369050495605767385076192603647268934346672446800321346752265374446417417795850255403162162787805361811457661151240968681805967229192 (-903371692046801409/250000000000000000:ℚ) true))

private theorem p465_packedTree7OK : p465_packedTree7.check p465_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p465_packedTree8 : ScopedClippedTree 27 10 :=
  .split 1 true p465_packedTree6 p465_packedTree7

private theorem p465_packedTree8OK : p465_packedTree8.check p465_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p465_packedTree6OK,p465_packedTree7OK⟩

private def p465_packedTree9 : ScopedClippedTree 27 10 :=
  .leaf (![asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132347159932069205121261343840283195477513519606541475155529624979039070655503655200149482458768212430603761055742037380558506390617905123464596731683575884660267891027888547400581745368550491894859750547778033991016589095313332032624453164695816 (-901933669943847293/250000000000000000:ℚ) true)

private theorem p465_packedTree9OK : p465_packedTree9.check p465_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p465_packedTree10 : ScopedClippedTree 27 10 :=
  .split 2 false p465_packedTree8 p465_packedTree9

private theorem p465_packedTree10OK : p465_packedTree10.check p465_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p465_packedTree8OK,p465_packedTree9OK⟩

private theorem p465_tree_checked : p465_tree.check p465_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p465_tree=p465_packedTree10 from rfl]
  exact p465_packedTree10OK

private theorem p465_numeric300PositiveNoncyclic303d100To76d25Off01MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p465_model.core.parameters p X p465_model.core.orders p465_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p465_model.core.signs i (p465_model.core.orders i 0))
    (bank : p465_tree.BanksSound p465_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p465_model.core.orders p465_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p465_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p465_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p465_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p465_cap_checked,fun j => Fin.elim0 j⟩ ranges p465_tree bank p465_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off01MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p465_model.core.parameters.k:ℝ) (p465_model.core.parameters.A:ℝ)
      (p465_model.core.parameters.d:ℝ) (pairOrbitRow P) p465_model.core.orders p465_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p465_model.core.orders p465_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p465_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p465_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p465_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p465_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p465_model.core.parameters.firstTail:ℝ)+(p465_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p465_model.core.signs i (p465_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p465_numeric300PositiveNoncyclic303d100To76d25Off01MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 0 1 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 0 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off01MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off01MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p471_supportWords : Array ℕ := #[399014661690972829232653171942757165281564844102911459154278458394897315605240503798124181677999838592228152438818738049097424983141546907647901399368596597394774056129417908324890259211623094935000043759001210607968859995500447781537758807763831875816427994961889613257957911826283377035307010683434818401398324766743903774825358461322156969935784175648062026706531249997223139590311674746410809655095110072773831,
  959693595221329386844895018540387479117102474609623344964201006806019146098616902502634164028648464707756613532135258439112505885633822904154725718288747443435704467932248912700208157234367500015949329369293350101218822708483818303806129025277227169490814050493840874718519589351131600495459693147754003682523126918636158327975179023126940664330361102989429855046401333859313851722515245380308014262872313954642428,
  1002745739476407502646692473957138445127269257172789034623591172676324558780450400704756677099022772138781547795052396245315748183691265597527065162005118670945684484736093995652304868259189853967555610088423878253278599823336834111157759215225567833918124895108043802635452769287452713654911954215601486850708924097145454117451142702178529393896792686923893494971444319641445001583430423696923872708899414234749292,
  108611244193381759154969171786453014471210668112374592475783937166702608768902]

private def p471_model : ClippedChartReplay 64 51 11 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p471_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p471_tree : ScopedClippedTree 51 11 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139953176457749118678889197720316024584921766106838729871339378244680894824054939780722590635841999680284852717691353883231774251262323532181102802961919035716029102609895030727386257865539944969353170455406715982439658757980384906349960884093184 (-226030939278347432739/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138833184455407548560797560588073587529980950562622039245190536586289694673396354327585807868939398140968144179971764428502451364654776616987645437497603962473833565311803354031600790037279342267927513740991738728063007544424658242936210203975808 (-451900627917718538551/125000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142125282159260221473844134804440040542492413497953194651071044462888548689322028900681779210702838567034543895859159887463517096348082989408744028563783105669687997689405695934816263533896619691438230334655510302667932439041242247832291203055872 (-904749186015283732287/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119576766228123936536633546404070042810896799721834386425876968112928566427041466034894870776000594594525654952891795934968358200162219539564044925972966179677462592270281941915776224030379574150799856040218452078165092643770927871931730563907713 (-898256536513658799/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142136300011233330081706213014035925302183499561896988792041546869485522208647983007322872592148466745099156174111535891988470604373924882776800330594557309211515856356435307153403692809320031663967633074474812500336646239738553703734973859942528 (-1809504747691347537/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3123453956151529518615078812296916394365996329328359484380232350961661573169719308613199724617344927541519647548204140849704489365790682959041375149048455311261625019723911623403766241002924034332596404888613931012718189125420474620756767210963204 (-899372922756804187/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134135854803689257664421660169348098458315951222911235072372543377850822894579188437576457593305112148832220390034129019369125703538410608812494959743050172144113142268453749942441629831373470663989898045538555682046464994724909137203694491021442 (-7050380513488603/1953125000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136541471245007422191745476518376016244987472320807818395006982389220067950986505880801781553289050800391225021100151881508915632250008253826310746279993372294136077004565364502365087042816151615978615149863362326961352616255457204258985519415426 (-1806282733959764569/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3123461301386178289647120675119530903651337572000613895470845141666031161295961232150344667104837512537616450334976822977609340277482777592005605933986431159103111466842401271851132483779186104470287440572404188542175054150497103290161966938734851 (-112421884589022387/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3120246979819422001577297889542362668338657852181472337350022025408856454248336044502590275967556160476220821257670379449402797171351983499631975423579873322077188823494116040873192669036847778814848141934269676508638939652265355911976790047875202 (-1796899065377146311/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139346230862768626814033410659178443994091305574038789783645005748545102482440827500689794301240906009378326350534934215342899479950480828267280083986183805855945983671264408210784440889118723874992587475723290547568292428204131597105075094564994 (-112993624513077069/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137867572615346329627875389644696200229551609071926047340214497787958078775985242896649213387351211305067963476940128033840249707831912616069704118352308156986644447240400909838790990751323993106785252221472009694035693869426674603848087174332679 (-451761606344732968617/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124470932540269331498407987826087051824639669308407618418696097877295626415216502182649184714391412697776048903504919436151030017079494006834811458805871639191535586773118365203425760432968565557847050663639618569069046048724352132788896905789705 (-179933154411579941/50000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3059507906115662835255010001112988461688613586955062978626404894169361753534124889087589810280711895556575230103570329545061083857729301223814456398565249122682757735100414742238444935169080411289689231536763775997809963801822110953757165581467913 (-352384076451296811/100000000000000000:ℚ) true))

private theorem p471_cap_checked : ∀ j,ClippedCapPowers.Valid (p471_model.capPower j) (p471_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p471_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤51) (j : Fin n) :
    Fin 51 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p471_supportThrough32 : ∀ j : Fin 32,((p471_model.core.support (p471_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p471_model.core.support (p471_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p471_supportThrough51 : ∀ j : Fin 19,((p471_model.core.support (p471_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 19,((p471_model.core.support (p471_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p471_support_checked : ∀ j,((p471_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p471_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p471_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h51 : j.val<51
  · let offset : Fin 19 := ⟨j.val-32,by omega⟩
    have atIndex : p471_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p471_supportThrough51 offset
    rwa [atIndex] at valid
  omega

private def p471_packedTree0 : ScopedClippedTree 51 11 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139953176457749118678889197720316024584921766106838729871339378244680894824054939780722590635841999680284852717691353883231774251262323532181102802961919035716029102609895030727386257865539944969353170455406715982439658757980384906349960884093184 (-226030939278347432739/62500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138833184455407548560797560588073587529980950562622039245190536586289694673396354327585807868939398140968144179971764428502451364654776616987645437497603962473833565311803354031600790037279342267927513740991738728063007544424658242936210203975808 (-451900627917718538551/125000000000000000000:ℚ) true))

private theorem p471_packedTree0OK : p471_packedTree0.check p471_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p471_packedTree1 : ScopedClippedTree 51 11 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142125282159260221473844134804440040542492413497953194651071044462888548689322028900681779210702838567034543895859159887463517096348082989408744028563783105669687997689405695934816263533896619691438230334655510302667932439041242247832291203055872 (-904749186015283732287/250000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3119576766228123936536633546404070042810896799721834386425876968112928566427041466034894870776000594594525654952891795934968358200162219539564044925972966179677462592270281941915776224030379574150799856040218452078165092643770927871931730563907713 (-898256536513658799/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142136300011233330081706213014035925302183499561896988792041546869485522208647983007322872592148466745099156174111535891988470604373924882776800330594557309211515856356435307153403692809320031663967633074474812500336646239738553703734973859942528 (-1809504747691347537/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3123453956151529518615078812296916394365996329328359484380232350961661573169719308613199724617344927541519647548204140849704489365790682959041375149048455311261625019723911623403766241002924034332596404888613931012718189125420474620756767210963204 (-899372922756804187/250000000000000000:ℚ) true)))

private theorem p471_packedTree1OK : p471_packedTree1.check p471_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p471_packedTree2 : ScopedClippedTree 51 11 :=
  .split 1 false p471_packedTree0 p471_packedTree1

private theorem p471_packedTree2OK : p471_packedTree2.check p471_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p471_packedTree0OK,p471_packedTree1OK⟩

private def p471_packedTree3 : ScopedClippedTree 51 11 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3134135854803689257664421660169348098458315951222911235072372543377850822894579188437576457593305112148832220390034129019369125703538410608812494959743050172144113142268453749942441629831373470663989898045538555682046464994724909137203694491021442 (-7050380513488603/1953125000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136541471245007422191745476518376016244987472320807818395006982389220067950986505880801781553289050800391225021100151881508915632250008253826310746279993372294136077004565364502365087042816151615978615149863362326961352616255457204258985519415426 (-1806282733959764569/500000000000000000:ℚ) true))

private theorem p471_packedTree3OK : p471_packedTree3.check p471_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p471_packedTree4 : ScopedClippedTree 51 11 :=
  .split 0 true p471_packedTree2 p471_packedTree3

private theorem p471_packedTree4OK : p471_packedTree4.check p471_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p471_packedTree2OK,p471_packedTree3OK⟩

private def p471_packedTree5 : ScopedClippedTree 51 11 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3123461301386178289647120675119530903651337572000613895470845141666031161295961232150344667104837512537616450334976822977609340277482777592005605933986431159103111466842401271851132483779186104470287440572404188542175054150497103290161966938734851 (-112421884589022387/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3120246979819422001577297889542362668338657852181472337350022025408856454248336044502590275967556160476220821257670379449402797171351983499631975423579873322077188823494116040873192669036847778814848141934269676508638939652265355911976790047875202 (-1796899065377146311/500000000000000000:ℚ) true))

private theorem p471_packedTree5OK : p471_packedTree5.check p471_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p471_packedTree6 : ScopedClippedTree 51 11 :=
  .split 2 true p471_packedTree4 p471_packedTree5

private theorem p471_packedTree6OK : p471_packedTree6.check p471_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p471_packedTree4OK,p471_packedTree5OK⟩

private def p471_packedTree7 : ScopedClippedTree 51 11 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139346230862768626814033410659178443994091305574038789783645005748545102482440827500689794301240906009378326350534934215342899479950480828267280083986183805855945983671264408210784440889118723874992587475723290547568292428204131597105075094564994 (-112993624513077069/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137867572615346329627875389644696200229551609071926047340214497787958078775985242896649213387351211305067963476940128033840249707831912616069704118352308156986644447240400909838790990751323993106785252221472009694035693869426674603848087174332679 (-451761606344732968617/125000000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124470932540269331498407987826087051824639669308407618418696097877295626415216502182649184714391412697776048903504919436151030017079494006834811458805871639191535586773118365203425760432968565557847050663639618569069046048724352132788896905789705 (-179933154411579941/50000000000000000:ℚ) true))

private theorem p471_packedTree7OK : p471_packedTree7.check p471_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p471_packedTree8 : ScopedClippedTree 51 11 :=
  .split 1 true p471_packedTree6 p471_packedTree7

private theorem p471_packedTree8OK : p471_packedTree8.check p471_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p471_packedTree6OK,p471_packedTree7OK⟩

private def p471_packedTree9 : ScopedClippedTree 51 11 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3059507906115662835255010001112988461688613586955062978626404894169361753534124889087589810280711895556575230103570329545061083857729301223814456398565249122682757735100414742238444935169080411289689231536763775997809963801822110953757165581467913 (-352384076451296811/100000000000000000:ℚ) true)

private theorem p471_packedTree9OK : p471_packedTree9.check p471_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p471_packedTree10 : ScopedClippedTree 51 11 :=
  .split 2 false p471_packedTree8 p471_packedTree9

private theorem p471_packedTree10OK : p471_packedTree10.check p471_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p471_packedTree8OK,p471_packedTree9OK⟩

private theorem p471_tree_checked : p471_tree.check p471_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p471_tree=p471_packedTree10 from rfl]
  exact p471_packedTree10OK

private theorem p471_numeric300PositiveNoncyclic303d100To76d25Off10MinTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p471_model.core.parameters p X p471_model.core.orders p471_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p471_model.core.signs i (p471_model.core.orders i 0))
    (bank : p471_tree.BanksSound p471_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p471_model.core.orders p471_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p471_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p471_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p471_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p471_cap_checked,fun j => Fin.elim0 j⟩ ranges p471_tree bank p471_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off10MinTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p471_model.core.parameters.k:ℝ) (p471_model.core.parameters.A:ℝ)
      (p471_model.core.parameters.d:ℝ) (pairOrbitRow P) p471_model.core.orders p471_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p471_model.core.orders p471_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p471_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p471_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p471_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p471_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p471_model.core.parameters.firstTail:ℝ)+(p471_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p471_model.core.signs i (p471_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p471_numeric300PositiveNoncyclic303d100To76d25Off10MinTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 1 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off10MinCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off10MinTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p473_supportWords : Array ℕ := #[959693595221329386844895023943117027903584763139531462450645663125006051523086433581208165750439295673325898737782204563038140997690859233141042978079245632494233263593440405689913758108162130636351034169840509187725598744558264806405620915678222349694858449564516473036822433462013821878417087549319194005589577776893787328723047343059620407618625611443566121362218687821140186185707446354985900688462508588215027,
  877700465269877981235547491772922251378441632663311557445735372149673225664240787838805017034681745025336007156519886254709593872156996323938786055727032725625840065732037447038132381418137235798740527376782985998429232111620052616343867054950291274850384146739498140094286209769738207716865814910414556225690293283114320054900776634390408557658097972987700244145574621656565032170954647422747201192782483106686133,
  414268048087524694407655553343779961981307318130900767705641951894819008123862127406912548682486511932513478272349703593895780849324888255189279440152965294964674797003455343143692046896678723342552536050126378361619553168381962932574419750975693132163984403454340447636846324864271800813776698255571920475630945020558672095264107758788853962625769649626936354719063095679923103593715398667448150769181226134342980,
  682752544711917513351044917349789274684911301120483581281921730628507506358948169754761966926015118741894007632416431818279307375]

private def p473_model : ClippedChartReplay 64 53 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p473_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p473_tree : ScopedClippedTree 53 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141865333784103258046125378363190544303802107370972530376189827733673193344283947146760328129460833435807505032421907684740939986756006094343396548254288423142709611751834187249088076874887542742820033713895056160177543905238947427248690223350016 (-1809348702807059119/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140578667467870865678941317922575825936971685460745511109931963024122777695659802438872536671320740950352908302328500295912245135131123512583946389019263809649062471313786592819115292177945294054128330702469118292873584663540986800813034933231744 (-904303858885433229/250000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3108852775734856087107090126957001101646048656569720974837549135440594335943431522341602717429452686147005611221686575440623563280891536860865498719803437416639568777154391705052709443989180143867373186212574371780188527461140603680597752071291136 (-179033733406293519/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131144312641013078216866228000961003869782082739136862174883566958070315720345366992767763645264711311909253146820314017445815944994474146504158170306557134538276523366867968810675692814263931171754335749684262977984544149354071800786740648575232 (-901587311485879033/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100693053541933179489891683672325707734466486411670376132747155720263890881677603192579426506702477178789758372293448360905082788089174238246361574602604413292143625909269449184973407869631779801694603322602665387026928349313939731302690474696832 (-892819128870069967/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130832374590824835564558629601934934109402127301406806027393669075347938609292629597602616284206563839685811421516798340065422402931633382016770904263529509344261285772723774181469811942699411758254004150853419209387012144760839680722283373260928 (-901497490502262873/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140807906510932719402487858482098113756787034568608424464858962329886122809321268275623277561479926249221114320130519714501006251005757480704700443033785871012207669626424374300031094534624127189827778045197412209229385207601413633233979863343234 (-1808739749776219193/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131372718182270416514586240553524805301184507365155591103478300065649544338089931561460764271245397949347046087077719592851692301778594628464070067987010977835395823755428353650453873862305887876719210700217281981875476886570426069444251016462596 (-1803306215407555539/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137683629185951748240626334957648364185589347452065944705742658173438686940832229959152188437488678264816594140859961346470892796239835085189836563892113754472522070687590618240373684996785456227520370804552259321079260647118303814916375445471493 (-903470250139171479/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137152011316517847359927152004755528067596033681841458769958433111538285298006673318823145357648911921262256123948140040969540195170553631301949477209736687358294539529199636206351535884083666093078209847111493801322708633814853708866125119434882 (-903317188053905457/250000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129468010278290680296015234725720073282019927422463189891753353407132241772616099637459660948272425105002802097284915694328952282748078842076824129583770677617947944688496538549637308125505734769630623596345256240154212367820100270425478926401798 (-112638079002242513/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127894280731336807895887759616919312879074629506172967814572997766627512709007675627736908518327526679197570432145791846871825125755610898210657530757773059708672202845772700670559582771964727121607447711646586676929768278942554078018323990847616 (-1801302971284214327/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128494740640404553306719064448624610475094999410384710638913239182052181805191581121855955587935951319782175101513062539676583725868165605878856836364056590652778078866566906899008897818969265174221710772250110649396019877301197988420648946336008 (-900824384377440859/250000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141646383278936033417393288917515994125325977933064854700927905707056465796548819765092816700106877495560166960988142589231295242256636348386911962632232280027741204320637041792143661028015743996914818245048137970684139816611021950541614845755656 (-1809222623568309839/500000000000000000:ℚ) true))

private theorem p473_cap_checked : ∀ j,ClippedCapPowers.Valid (p473_model.capPower j) (p473_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p473_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤53) (j : Fin n) :
    Fin 53 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p473_supportThrough32 : ∀ j : Fin 32,((p473_model.core.support (p473_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p473_model.core.support (p473_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p473_supportThrough53 : ∀ j : Fin 21,((p473_model.core.support (p473_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 21,((p473_model.core.support (p473_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p473_support_checked : ∀ j,((p473_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p473_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p473_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h53 : j.val<53
  · let offset : Fin 21 := ⟨j.val-32,by omega⟩
    have atIndex : p473_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p473_supportThrough53 offset
    rwa [atIndex] at valid
  omega

private def p473_packedTree0 : ScopedClippedTree 53 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141865333784103258046125378363190544303802107370972530376189827733673193344283947146760328129460833435807505032421907684740939986756006094343396548254288423142709611751834187249088076874887542742820033713895056160177543905238947427248690223350016 (-1809348702807059119/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140578667467870865678941317922575825936971685460745511109931963024122777695659802438872536671320740950352908302328500295912245135131123512583946389019263809649062471313786592819115292177945294054128330702469118292873584663540986800813034933231744 (-904303858885433229/250000000000000000:ℚ) true))

private theorem p473_packedTree0OK : p473_packedTree0.check p473_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p473_packedTree1 : ScopedClippedTree 53 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3108852775734856087107090126957001101646048656569720974837549135440594335943431522341602717429452686147005611221686575440623563280891536860865498719803437416639568777154391705052709443989180143867373186212574371780188527461140603680597752071291136 (-179033733406293519/50000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131144312641013078216866228000961003869782082739136862174883566958070315720345366992767763645264711311909253146820314017445815944994474146504158170306557134538276523366867968810675692814263931171754335749684262977984544149354071800786740648575232 (-901587311485879033/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100693053541933179489891683672325707734466486411670376132747155720263890881677603192579426506702477178789758372293448360905082788089174238246361574602604413292143625909269449184973407869631779801694603322602665387026928349313939731302690474696832 (-892819128870069967/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130832374590824835564558629601934934109402127301406806027393669075347938609292629597602616284206563839685811421516798340065422402931633382016770904263529509344261285772723774181469811942699411758254004150853419209387012144760839680722283373260928 (-901497490502262873/250000000000000000:ℚ) true)))

private theorem p473_packedTree1OK : p473_packedTree1.check p473_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p473_packedTree2 : ScopedClippedTree 53 10 :=
  .split 1 false p473_packedTree0 p473_packedTree1

private theorem p473_packedTree2OK : p473_packedTree2.check p473_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree0OK,p473_packedTree1OK⟩

private def p473_packedTree3 : ScopedClippedTree 53 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3140807906510932719402487858482098113756787034568608424464858962329886122809321268275623277561479926249221114320130519714501006251005757480704700443033785871012207669626424374300031094534624127189827778045197412209229385207601413633233979863343234 (-1808739749776219193/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131372718182270416514586240553524805301184507365155591103478300065649544338089931561460764271245397949347046087077719592851692301778594628464070067987010977835395823755428353650453873862305887876719210700217281981875476886570426069444251016462596 (-1803306215407555539/500000000000000000:ℚ) true))

private theorem p473_packedTree3OK : p473_packedTree3.check p473_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p473_packedTree4 : ScopedClippedTree 53 10 :=
  .split 0 true p473_packedTree2 p473_packedTree3

private theorem p473_packedTree4OK : p473_packedTree4.check p473_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree2OK,p473_packedTree3OK⟩

private def p473_packedTree5 : ScopedClippedTree 53 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137683629185951748240626334957648364185589347452065944705742658173438686940832229959152188437488678264816594140859961346470892796239835085189836563892113754472522070687590618240373684996785456227520370804552259321079260647118303814916375445471493 (-903470250139171479/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137152011316517847359927152004755528067596033681841458769958433111538285298006673318823145357648911921262256123948140040969540195170553631301949477209736687358294539529199636206351535884083666093078209847111493801322708633814853708866125119434882 (-903317188053905457/250000000000000000:ℚ) true))

private theorem p473_packedTree5OK : p473_packedTree5.check p473_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p473_packedTree6 : ScopedClippedTree 53 10 :=
  .split 2 true p473_packedTree4 p473_packedTree5

private theorem p473_packedTree6OK : p473_packedTree6.check p473_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree4OK,p473_packedTree5OK⟩

private def p473_packedTree7 : ScopedClippedTree 53 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3129468010278290680296015234725720073282019927422463189891753353407132241772616099637459660948272425105002802097284915694328952282748078842076824129583770677617947944688496538549637308125505734769630623596345256240154212367820100270425478926401798 (-112638079002242513/31250000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3127894280731336807895887759616919312879074629506172967814572997766627512709007675627736908518327526679197570432145791846871825125755610898210657530757773059708672202845772700670559582771964727121607447711646586676929768278942554078018323990847616 (-1801302971284214327/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3128494740640404553306719064448624610475094999410384710638913239182052181805191581121855955587935951319782175101513062539676583725868165605878856836364056590652778078866566906899008897818969265174221710772250110649396019877301197988420648946336008 (-900824384377440859/250000000000000000:ℚ) true))

private theorem p473_packedTree7OK : p473_packedTree7.check p473_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p473_packedTree8 : ScopedClippedTree 53 10 :=
  .split 1 true p473_packedTree6 p473_packedTree7

private theorem p473_packedTree8OK : p473_packedTree8.check p473_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree6OK,p473_packedTree7OK⟩

private def p473_packedTree9 : ScopedClippedTree 53 10 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141646383278936033417393288917515994125325977933064854700927905707056465796548819765092816700106877495560166960988142589231295242256636348386911962632232280027741204320637041792143661028015743996914818245048137970684139816611021950541614845755656 (-1809222623568309839/500000000000000000:ℚ) true)

private theorem p473_packedTree9OK : p473_packedTree9.check p473_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p473_packedTree10 : ScopedClippedTree 53 10 :=
  .split 2 false p473_packedTree8 p473_packedTree9

private theorem p473_packedTree10OK : p473_packedTree10.check p473_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p473_packedTree8OK,p473_packedTree9OK⟩

private theorem p473_tree_checked : p473_tree.check p473_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p473_tree=p473_packedTree10 from rfl]
  exact p473_packedTree10OK

private theorem p473_numeric300PositiveNoncyclic303d100To76d25Off10MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p473_model.core.parameters p X p473_model.core.orders p473_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p473_model.core.signs i (p473_model.core.orders i 0))
    (bank : p473_tree.BanksSound p473_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p473_model.core.orders p473_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p473_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p473_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p473_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p473_cap_checked,fun j => Fin.elim0 j⟩ ranges p473_tree bank p473_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off10MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p473_model.core.parameters.k:ℝ) (p473_model.core.parameters.A:ℝ)
      (p473_model.core.parameters.d:ℝ) (pairOrbitRow P) p473_model.core.orders p473_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p473_model.core.orders p473_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p473_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p473_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p473_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p473_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p473_model.core.parameters.firstTail:ℝ)+(p473_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p473_model.core.signs i (p473_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p473_numeric300PositiveNoncyclic303d100To76d25Off10MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off10MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off10MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p481_supportWords : Array ℕ := #[908721329269877851022469163693381111665678700191086665419238504936122653920394937245837727495878879331689403020423492167817774473460610855449304035585130686720582056003109971319115596260322939542946316777028850457086028237570929156000127307546103200785161461673646533942746167740700696904516074932159462858135815769612265029547596442232288857710628569612429953435285971216896712882064851964488959050610307468602567,
  412159657617139526598213517253865978970054714111667826806937273211159722147192723116208015873116353096751456147518214801378258830998149834143741017231038840710243918658498190029021639143482403720903312929267417192370865421359812616869443535822074273556811386353064859333980806984595820397968599750491760682617898201920430243925841245982259375569853062621827869503570218886184396429377001053319746795068213385832392,
  4069849964598603706647717986154791452001578881327893116306660999132034489458916423955583978412561305351799527913323624830238524026008890293814730397047021798587448457893012191506643462530891040185238206692875307227365360880645065894618251197705773523275856446]

private def p481_model : ClippedChartReplay 64 42 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p481_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p481_tree : ScopedClippedTree 42 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141630077899892952663551981691126819749367194365477881733820592002745567764750934819553487786460714157914011339167939396884586354559837487359014070069997884416038135404485254691890899643904847546471050331237170692396908922128177666256229590020227 (-1809213182002759719/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141630077899892952663551981691126819749367194365477881733820592002745567764750934819553487786460714157914011339167939396884586354559837487359014070069997885206732878458318938371924402996411824481825241029194022927193538802295306999564504351076480 (-452303297459478717/125000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137230021875996181077597729305962939541081878908384659137076944385681975026491551655366450962038609684240357833451513121879686201997495229045132886002068019352260051696633768082807572793280590382922483688876554739258634768807075397693759495377027 (-18066792883997079/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136372921552057362936170644392653073611028846431075687802700074896051679000540430689251338829183234856968150447107331962599079064750791194266058655863844352752830549065355118392341884641261429551597954312450114491227933367818061401235247448543363 (-1806185717927360533/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137230021875996181077597729305962939541081878908384659137076944385681975026491551655366450962038609684240357833451513121879702636773625279634987147147869850490109847260658415119146621871677351634573196804562131929545480577250363227762800270069888 (-1806679297766362581/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136398864295710294354128037831455131990373629041211506559360149536529293456374583487255524904763910723825520077998187963377033442604803058776020581839312220695779990656902366173707186145790211253247984123617116290859114585211926525221197248168067 (-451550163793658961/125000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141821809361769754073564039177540664350655896816837224452566685001580216322491685079734076300493776074463710347917832867586471429216883055795500600963793498060799730556365678162797100589516396155210138529847323068984659760241355433926680602706180 (-72372943737050487/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141156492593570166028465155500927985672297302466841648928182329948793642292034873293607768823365146301035285818792160187708356727759143824780701772898311550008082261277779120269985401484529871935026575217524396691532861722725248328965547837325572 (-1808940507210409111/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132146832982837672141131113461217576342473037751751892116778981721914985743760984530461543821235005982141039023127562566280650303237575382249572149247510509373004190501984137505060665072351516778702704404931326589622087784245740098215918003404931 (-1803751983555760041/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135585757238869748716035247956040868037422646753822016575185689759750550674650042070991135752228916693560713074562353931599365969346147432777972820591316595145558108975369773234901294964236304977710810668106194080659792086902715947283082097164548 (-1805732394528009793/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101738290851218983612380198548981626594106694910019217090789659162215863539463919148737362215903893487077586806883025327771628720859666588720709418455559660058878026544404844736523377522516103939439748942112287355598253683914474284340070968549505 (-893120078070550383/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113945419664105198376019023196198384397700962576802745343997264041217707354504898065326369080789869762596408850342910655150160509437110580227087169090453891548840760370007708386155606791348119086673194631574682050962746237468601964117317794103559 (-1793270087311059231/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3110970886147619638723948314028525201896608414009501007349720920719264169893669061650715344341129942108923321148348882268032765804681437103279459138797870135197895827624477688241600975004404982344734694594862856572169965305471281285643200831127816 (-447889278067215333/125000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136996875793228147506377153055668009852202864871574057472405923298999991803656207150488714736646114313596668360206066854105563270996535999113526236794635894299320876865700561658115040684268377898177884187346779536606927039993401298477379438477576 (-1806545043616111159/500000000000000000:ℚ) true))

private theorem p481_cap_checked : ∀ j,ClippedCapPowers.Valid (p481_model.capPower j) (p481_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p481_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤42) (j : Fin n) :
    Fin 42 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p481_supportThrough32 : ∀ j : Fin 32,((p481_model.core.support (p481_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p481_model.core.support (p481_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p481_supportThrough42 : ∀ j : Fin 10,((p481_model.core.support (p481_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 10,((p481_model.core.support (p481_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p481_support_checked : ∀ j,((p481_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p481_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p481_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h42 : j.val<42
  · let offset : Fin 10 := ⟨j.val-32,by omega⟩
    have atIndex : p481_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p481_supportThrough42 offset
    rwa [atIndex] at valid
  omega

private def p481_packedTree0 : ScopedClippedTree 42 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141630077899892952663551981691126819749367194365477881733820592002745567764750934819553487786460714157914011339167939396884586354559837487359014070069997884416038135404485254691890899643904847546471050331237170692396908922128177666256229590020227 (-1809213182002759719/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141630077899892952663551981691126819749367194365477881733820592002745567764750934819553487786460714157914011339167939396884586354559837487359014070069997885206732878458318938371924402996411824481825241029194022927193538802295306999564504351076480 (-452303297459478717/125000000000000000:ℚ) true))

private theorem p481_packedTree0OK : p481_packedTree0.check p481_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p481_packedTree1 : ScopedClippedTree 42 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137230021875996181077597729305962939541081878908384659137076944385681975026491551655366450962038609684240357833451513121879686201997495229045132886002068019352260051696633768082807572793280590382922483688876554739258634768807075397693759495377027 (-18066792883997079/5000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136372921552057362936170644392653073611028846431075687802700074896051679000540430689251338829183234856968150447107331962599079064750791194266058655863844352752830549065355118392341884641261429551597954312450114491227933367818061401235247448543363 (-1806185717927360533/500000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137230021875996181077597729305962939541081878908384659137076944385681975026491551655366450962038609684240357833451513121879702636773625279634987147147869850490109847260658415119146621871677351634573196804562131929545480577250363227762800270069888 (-1806679297766362581/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136398864295710294354128037831455131990373629041211506559360149536529293456374583487255524904763910723825520077998187963377033442604803058776020581839312220695779990656902366173707186145790211253247984123617116290859114585211926525221197248168067 (-451550163793658961/125000000000000000:ℚ) true)))

private theorem p481_packedTree1OK : p481_packedTree1.check p481_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p481_packedTree2 : ScopedClippedTree 42 10 :=
  .split 1 false p481_packedTree0 p481_packedTree1

private theorem p481_packedTree2OK : p481_packedTree2.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree0OK,p481_packedTree1OK⟩

private def p481_packedTree3 : ScopedClippedTree 42 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141821809361769754073564039177540664350655896816837224452566685001580216322491685079734076300493776074463710347917832867586471429216883055795500600963793498060799730556365678162797100589516396155210138529847323068984659760241355433926680602706180 (-72372943737050487/20000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3141156492593570166028465155500927985672297302466841648928182329948793642292034873293607768823365146301035285818792160187708356727759143824780701772898311550008082261277779120269985401484529871935026575217524396691532861722725248328965547837325572 (-1808940507210409111/500000000000000000:ℚ) true))

private theorem p481_packedTree3OK : p481_packedTree3.check p481_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p481_packedTree4 : ScopedClippedTree 42 10 :=
  .split 0 true p481_packedTree2 p481_packedTree3

private theorem p481_packedTree4OK : p481_packedTree4.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree2OK,p481_packedTree3OK⟩

private def p481_packedTree5 : ScopedClippedTree 42 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3132146832982837672141131113461217576342473037751751892116778981721914985743760984530461543821235005982141039023127562566280650303237575382249572149247510509373004190501984137505060665072351516778702704404931326589622087784245740098215918003404931 (-1803751983555760041/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3135585757238869748716035247956040868037422646753822016575185689759750550674650042070991135752228916693560713074562353931599365969346147432777972820591316595145558108975369773234901294964236304977710810668106194080659792086902715947283082097164548 (-1805732394528009793/500000000000000000:ℚ) true))

private theorem p481_packedTree5OK : p481_packedTree5.check p481_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p481_packedTree6 : ScopedClippedTree 42 10 :=
  .split 2 true p481_packedTree4 p481_packedTree5

private theorem p481_packedTree6OK : p481_packedTree6.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree4OK,p481_packedTree5OK⟩

private def p481_packedTree7 : ScopedClippedTree 42 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3101738290851218983612380198548981626594106694910019217090789659162215863539463919148737362215903893487077586806883025327771628720859666588720709418455559660058878026544404844736523377522516103939439748942112287355598253683914474284340070968549505 (-893120078070550383/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3113945419664105198376019023196198384397700962576802745343997264041217707354504898065326369080789869762596408850342910655150160509437110580227087169090453891548840760370007708386155606791348119086673194631574682050962746237468601964117317794103559 (-1793270087311059231/500000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3110970886147619638723948314028525201896608414009501007349720920719264169893669061650715344341129942108923321148348882268032765804681437103279459138797870135197895827624477688241600975004404982344734694594862856572169965305471281285643200831127816 (-447889278067215333/125000000000000000:ℚ) true))

private theorem p481_packedTree7OK : p481_packedTree7.check p481_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p481_packedTree8 : ScopedClippedTree 42 10 :=
  .split 1 true p481_packedTree6 p481_packedTree7

private theorem p481_packedTree8OK : p481_packedTree8.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree6OK,p481_packedTree7OK⟩

private def p481_packedTree9 : ScopedClippedTree 42 10 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3136996875793228147506377153055668009852202864871574057472405923298999991803656207150488714736646114313596668360206066854105563270996535999113526236794635894299320876865700561658115040684268377898177884187346779536606927039993401298477379438477576 (-1806545043616111159/500000000000000000:ℚ) true)

private theorem p481_packedTree9OK : p481_packedTree9.check p481_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p481_packedTree10 : ScopedClippedTree 42 10 :=
  .split 2 false p481_packedTree8 p481_packedTree9

private theorem p481_packedTree10OK : p481_packedTree10.check p481_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p481_packedTree8OK,p481_packedTree9OK⟩

private theorem p481_tree_checked : p481_tree.check p481_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p481_tree=p481_packedTree10 from rfl]
  exact p481_packedTree10OK

private theorem p481_numeric300PositiveNoncyclic303d100To76d25Off12MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p481_model.core.parameters p X p481_model.core.orders p481_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p481_model.core.signs i (p481_model.core.orders i 0))
    (bank : p481_tree.BanksSound p481_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p481_model.core.orders p481_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p481_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p481_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p481_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p481_cap_checked,fun j => Fin.elim0 j⟩ ranges p481_tree bank p481_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off12MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p481_model.core.parameters.k:ℝ) (p481_model.core.parameters.A:ℝ)
      (p481_model.core.parameters.d:ℝ) (pairOrbitRow P) p481_model.core.orders p481_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p481_model.core.orders p481_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p481_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p481_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p481_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p481_model.core.parameters.firstTail:ℝ)+(p481_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p481_model.core.signs i (p481_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p481_numeric300PositiveNoncyclic303d100To76d25Off12MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 1 2 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 1 2 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off12MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off12MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p485_supportWords : Array ℕ := #[415064887320341231482509565524750459129242792370761764932787859290253764575903505061417911564252095558530888219167957845916520951023336578688271449574219820628310249742725762862783175577011136190162200681257826604202020784186106727502789679797936918504719895406036878790896385344156409462571153362670420012277146584637462867513209045213305138786160964331734908355555727717884657891558769717879149072422409529245217,
  961240022533761750862840189155282346639562273173345940557712520920281183184119065481179187571014721996502999892168619359213215659203720668523363476152207926809213591849424493348106971363807692206966986319310910731233159792830912074516787470655986933578008887548191471729632157799542750635656790016559420012747304497726427291358965266409559683112311270386389090773909538447554626308747214801215698329671498076166119,
  6071989848802550689786476220806560212490624865305436089308752338553837005071617840715317826324318588782895167189365205297007904800685908546049179314176801250977170762947435470516343811601049438028319467035253921722946060364455220962556217427417445775835386206584373974437696488832505965719540847298199101480692423480187442903295903423609849920620779748536723598077455190648222978720520247]

private def p485_model : ClippedChartReplay 64 47 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p485_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p485_tree : ScopedClippedTree 47 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142222515354095692583172724330360068376637664012497985925497324557384280530078524861119425110749632498524020717784573457995001110328251987432665570613853677682951991953279405357792351790296136308811277006312585865915574824593544791715282051866754 (-904777193215747827/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137517632092276854734710183549636767819342687688741251122180497306163655159602685048646670058124773868695002510121473065990455148759238532619298760550342745894239819394194127886571697997021567317561529721324998329383914472620877575132625170129024 (-1806844935940608591/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142706363151381322441062839307982012787318006294836749178027645013879479546114025635248618697149617938841137104099536336890357395253414733555400617974682276525376779194877749087570044275024353288857439629372737418053089493176955493322381564055681 (-904916512125980509/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131163587370232779519992018296590529435424806124096675257099620263277184783188480112645611433886356743917354978594738511354977337349033733371990617820988754867191893038349416189062439911971539099811455733606089480706455405025558991519327748558977 (-360637148308502173/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143643844305553983085947421303890629435938351929502720394872013855016783531464281199045830140983165556212558530504482577369612779393590625691155010066784840676982988267645282654006202075792517173146629746201692060806180589947385947708757073953026 (-226296615003823117/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3133451966573416654683646473201702374386262619815737348538344747728459124450262545564497303847554799297412467098936615389321652574090893541585525078662349587588282423338556629601450009057762416299357459289052750349386536889977174093395500460900610 (-902251788478546209/250000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131377406629918497766768808616220695905411123067783527088426770974631847252125818877347149472658678717631992838399837284360952696213547121697841717322767082649541389902873031372054635802639597707159777978191002774826143807477677286282548668072066 (-1803308884660017879/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138834538895839770700483466025015470173720556894548330915991773790649933299498552124058961703464271508551000177392273852743137407134516935003173369925553280795268535178204697560323938874583464035294417548919733462830921029225474928615187069526146 (-1807603278399528731/500000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131014729157405191878616656527647323492172512706251190565070161430791888123960228414590613421681025778345563383763138437609548647367926878610916593038265618690447200652335342639358663935982980775566391127060498925849907234359231677689156957339905 (-1803099996013011681/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3125586392376550356121520693536841148671827887880920556590438027838234939307549602417327985911888437955541942436890188218060170548539285677704456281352962318927561234974786658202080020637996911044323374804191461173873014534470213040766966378590338 (-1799973944416611789/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138839565953595571882848729234997068130987471645454345362093906987511518916312727767315193029135027931309910597353931174458910794040988533001789435088663953790714687186538360858432653230049123576339903488241724557062155391657767419965370388152582 (-1807606167849217669/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139734903172797708813378449890705951430312036855838960572972945981185149458034715730523092612862924032561049378972061160856678500199188107780839074105585221979960877065434786349627906519127568302082632149966862330224387660684708886082598212698375 (-452030452006514997/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130982587244084564275788515683037544029108454795346147420169807409859364051800533199585911632375648983182333666408348711247838288746399492478998130207633982393415527091192314335368783356911815675233591047323857289730381268767966434173963002151176 (-1803081472944061083/500000000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100950735834060563095081331811673507935918331558616374210283271688094123036254109005986932467413933653224649837101413159467549113704927371456082067044176752505531585430002541788338108388491058701928002150802385252977653514180641551730619588772104 (-1785786637350190071/500000000000000000:ℚ) true))

private theorem p485_cap_checked : ∀ j,ClippedCapPowers.Valid (p485_model.capPower j) (p485_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def p485_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤47) (j : Fin n) :
    Fin 47 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem p485_supportThrough32 : ∀ j : Fin 32,((p485_model.core.support (p485_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((p485_model.core.support (p485_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p485_supportThrough47 : ∀ j : Fin 15,((p485_model.core.support (p485_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 15,((p485_model.core.support (p485_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem p485_support_checked : ∀ j,((p485_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : p485_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := p485_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h47 : j.val<47
  · let offset : Fin 15 := ⟨j.val-32,by omega⟩
    have atIndex : p485_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := p485_supportThrough47 offset
    rwa [atIndex] at valid
  omega

private def p485_packedTree0 : ScopedClippedTree 47 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142222515354095692583172724330360068376637664012497985925497324557384280530078524861119425110749632498524020717784573457995001110328251987432665570613853677682951991953279405357792351790296136308811277006312585865915574824593544791715282051866754 (-904777193215747827/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3137517632092276854734710183549636767819342687688741251122180497306163655159602685048646670058124773868695002510121473065990455148759238532619298760550342745894239819394194127886571697997021567317561529721324998329383914472620877575132625170129024 (-1806844935940608591/500000000000000000:ℚ) true))

private theorem p485_packedTree0OK : p485_packedTree0.check p485_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p485_packedTree1 : ScopedClippedTree 47 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142706363151381322441062839307982012787318006294836749178027645013879479546114025635248618697149617938841137104099536336890357395253414733555400617974682276525376779194877749087570044275024353288857439629372737418053089493176955493322381564055681 (-904916512125980509/250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131163587370232779519992018296590529435424806124096675257099620263277184783188480112645611433886356743917354978594738511354977337349033733371990617820988754867191893038349416189062439911971539099811455733606089480706455405025558991519327748558977 (-360637148308502173/100000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143643844305553983085947421303890629435938351929502720394872013855016783531464281199045830140983165556212558530504482577369612779393590625691155010066784840676982988267645282654006202075792517173146629746201692060806180589947385947708757073953026 (-226296615003823117/62500000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3133451966573416654683646473201702374386262619815737348538344747728459124450262545564497303847554799297412467098936615389321652574090893541585525078662349587588282423338556629601450009057762416299357459289052750349386536889977174093395500460900610 (-902251788478546209/250000000000000000:ℚ) true)))

private theorem p485_packedTree1OK : p485_packedTree1.check p485_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p485_packedTree2 : ScopedClippedTree 47 10 :=
  .split 1 false p485_packedTree0 p485_packedTree1

private theorem p485_packedTree2OK : p485_packedTree2.check p485_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree0OK,p485_packedTree1OK⟩

private def p485_packedTree3 : ScopedClippedTree 47 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131377406629918497766768808616220695905411123067783527088426770974631847252125818877347149472658678717631992838399837284360952696213547121697841717322767082649541389902873031372054635802639597707159777978191002774826143807477677286282548668072066 (-1803308884660017879/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138834538895839770700483466025015470173720556894548330915991773790649933299498552124058961703464271508551000177392273852743137407134516935003173369925553280795268535178204697560323938874583464035294417548919733462830921029225474928615187069526146 (-1807603278399528731/500000000000000000:ℚ) true))

private theorem p485_packedTree3OK : p485_packedTree3.check p485_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p485_packedTree4 : ScopedClippedTree 47 10 :=
  .split 0 true p485_packedTree2 p485_packedTree3

private theorem p485_packedTree4OK : p485_packedTree4.check p485_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree2OK,p485_packedTree3OK⟩

private def p485_packedTree5 : ScopedClippedTree 47 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3131014729157405191878616656527647323492172512706251190565070161430791888123960228414590613421681025778345563383763138437609548647367926878610916593038265618690447200652335342639358663935982980775566391127060498925849907234359231677689156957339905 (-1803099996013011681/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3125586392376550356121520693536841148671827887880920556590438027838234939307549602417327985911888437955541942436890188218060170548539285677704456281352962318927561234974786658202080020637996911044323374804191461173873014534470213040766966378590338 (-1799973944416611789/500000000000000000:ℚ) true))

private theorem p485_packedTree5OK : p485_packedTree5.check p485_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p485_packedTree6 : ScopedClippedTree 47 10 :=
  .split 2 true p485_packedTree4 p485_packedTree5

private theorem p485_packedTree6OK : p485_packedTree6.check p485_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree4OK,p485_packedTree5OK⟩

private def p485_packedTree7 : ScopedClippedTree 47 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138839565953595571882848729234997068130987471645454345362093906987511518916312727767315193029135027931309910597353931174458910794040988533001789435088663953790714687186538360858432653230049123576339903488241724557062155391657767419965370388152582 (-1807606167849217669/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139734903172797708813378449890705951430312036855838960572972945981185149458034715730523092612862924032561049378972061160856678500199188107780839074105585221979960877065434786349627906519127568302082632149966862330224387660684708886082598212698375 (-452030452006514997/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3130982587244084564275788515683037544029108454795346147420169807409859364051800533199585911632375648983182333666408348711247838288746399492478998130207633982393415527091192314335368783356911815675233591047323857289730381268767966434173963002151176 (-1803081472944061083/500000000000000000:ℚ) true))

private theorem p485_packedTree7OK : p485_packedTree7.check p485_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p485_packedTree8 : ScopedClippedTree 47 10 :=
  .split 1 true p485_packedTree6 p485_packedTree7

private theorem p485_packedTree8OK : p485_packedTree8.check p485_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree6OK,p485_packedTree7OK⟩

private def p485_packedTree9 : ScopedClippedTree 47 10 :=
  .leaf (![asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3100950735834060563095081331811673507935918331558616374210283271688094123036254109005986932467413933653224649837101413159467549113704927371456082067044176752505531585430002541788338108388491058701928002150802385252977653514180641551730619588772104 (-1785786637350190071/500000000000000000:ℚ) true)

private theorem p485_packedTree9OK : p485_packedTree9.check p485_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p485_packedTree10 : ScopedClippedTree 47 10 :=
  .split 2 false p485_packedTree8 p485_packedTree9

private theorem p485_packedTree10OK : p485_packedTree10.check p485_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p485_packedTree8OK,p485_packedTree9OK⟩

private theorem p485_tree_checked : p485_tree.check p485_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p485_tree=p485_packedTree10 from rfl]
  exact p485_packedTree10OK

private theorem p485_numeric300PositiveNoncyclic303d100To76d25Off20MaxTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p485_model.core.parameters p X p485_model.core.orders p485_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p485_model.core.signs i (p485_model.core.orders i 0))
    (bank : p485_tree.BanksSound p485_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p485_model.core.orders p485_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p485_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p485_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p485_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p485_cap_checked,fun j => Fin.elim0 j⟩ ranges p485_tree bank p485_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off20MaxTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p485_model.core.parameters.k:ℝ) (p485_model.core.parameters.A:ℝ)
      (p485_model.core.parameters.d:ℝ) (pairOrbitRow P) p485_model.core.orders p485_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p485_model.core.orders p485_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p485_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p485_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p485_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p485_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p485_model.core.parameters.firstTail:ℝ)+(p485_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p485_model.core.signs i (p485_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p485_numeric300PositiveNoncyclic303d100To76d25Off20MaxTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(2419/15000:ℚ),(-9881/15000:ℚ),(2419/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (-41/50:ℚ) (2419/2500:ℚ) 2 0 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (-41/50:ℚ) (2419/2500:ℚ) 2 0 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off20MaxCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off20MaxTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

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

private def p487_supportWords : Array ℕ := #[967411121034054631974326344760018303697195246384815721480335310970997826944833541596842585551382540093319911769757463432663806976388423971790706503464404462053116935914726154795130911094708006050842147651952345611107306830162634773796561663835326095307126151311097789487351404122887715477005844842408023405112896444900672861810560936249226824491194600003215837981133046124970378969348388842462142228472350219538162,
  4443409385144539514911816517949086667375076904523904663568903837258053493585227964471062828353475545287374987443620596249224323534999024610848120834865630022701402615496132724267199175462748453428643585397792364382427122981664086783449803975279799016423269303]

private def p487_model : ClippedChartReplay 64 26 10 0 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,0,2],![2,0,1]],![![true,true,true],![true,true,true],![true,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) p487_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21557865867/625000000000:ℚ),(-6203669087/250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4981442061611/5000000000000:ℚ),(43168281231/1250000000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1245373652777/1250000000000:ℚ),(21557865867/625000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(21557865867/625000000000:ℚ),(42743665433/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(119848647/25000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1513101113/312500000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9926237989133/10000000000000:ℚ),(1995360383/31250000000:ℚ),(6044981847/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(286719589/156250000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(286719589/156250000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(286719589/156250000000:ℚ),(286719589/156250000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(29977003729/2000000000000:ℚ)⟩]]
  bank := ![]

private def p487_tree : ScopedClippedTree 26 10 :=
  .split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143611389829056410641037847581547635702939416961273981842786084202638584049768969590352532136590715508347508718058584472367362327206925653216408243888045388950629686361953036933549572106548647012280850490121202678645331556718357522236267199029504 (-452588558752283991219/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097002594069579268474163716626414996657142748744792936312064777122499849195262885796103021252158209155640099581407483356434827522996156159485509739488303493849069646318401197429775918338644742929826867883129885455993534545302734942087401624244352 (-1783512953092580419/500000000000000000:ℚ) true)))
  (.split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139818149165483488588824111269231375678879629382398769266515380878359651097047339607146157822185176365637280839707672800072647501034128444534609675436788336893488679526563594161210647238087316437234829051542672169532339803455398575544814390309120 (-361633948735874806467/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138528513499074477247432721198881176080922618051968857057653055085175843897854371039817236711044139893545671358463624473787303408988603006897776845658776445078071812608030031450882849028775591677240504186713487547662249686214346048134547363066112 (-903713525297076769/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095755987933807511870998908495801145857268661430169719835423687792075993884154020140929004145213510964479002094141659870814246784948406856903847506758303379414069062133924370391730505405309240649191223027347079248967544712379129619405922542411904 (-1782795054811916421/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095755987933807511870998908495801145857268661430169719835423687792075993884154020140929004145213510964479002094141659870814246784948406856907359724737536055569471627990620851658711641287997210916235814931848004964244650391199115067758387103916160 (-445698765930026931/125000000000000000:ℚ) true)))))
  (.split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3096432166272391635744956425759671440884997604470822691602993585624220131735020933308082501848947873456798826133465973785443089086121745336268983818019976438345127146914278304779200020513265168551545130866074564081084953638667597457461096952459394 (-1783184491399520537/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094215832881400214392427715812906794799018821221038927874655909838922385052750163243220366972048762179218347818935934342813528595942805891551959112745242897040541969933641444264126946187733258852439370730629147086623584868527667459373724877648002 (-890954069208922191/250000000000000000:ℚ) true))))
  (.split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142246009686199182827565994942363856019551728967173982486801136718411991513061203219527032539812425206387609265084534470526895867099531493402804191446836630736047647057194485391234690963172897491002418690793917284597466500733472977726478515224704 (-22619598863229516387/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3112816780080546274546147392914074786475928043423080508964387000388585015320508668335728598547793747405892947478875707065204927360404422086920305425129407029201576199664671069529428977342807494743231764679255675308279679912925338067857299869446274 (-1792620110875627759/500000000000000000:ℚ) true))))
  (.split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138164716008512022871700125201234109316120849213190473082083634947116037253263561498702019917162360976242249243443107656465165146685644016455661532640161900532278304039857762286921434891752028702269083123353670543816842666420809194266331554988294 (-352972182586820129/97656250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095529718240923203834406879626899462458231476275592265205007911478710698919518955862917856330271201110284015148561901754153660334410081972713114555197694438363693798971252514963104114396790534902915948055640518484246773519520607688153739789320320 (-445666204919124433/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138221185755740474150122541659717312140968267937777973923173689241587643203091408814976811884627197396963670314294749599528073172204176024509593586929508349274119247263928207090032829509383533663529629994477892554686958712261164489366402851897608 (-56476565454152199/15625000000000000:ℚ) true))))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124030765446905158932210392381913138359563694176451345389821381254207083240082524022829856439240211029636672565065498097942815884422223082490907600723470905636197488771387623879519901375679890093829079659634620675730528926314182356907769939853576 (-1799078040011602683/500000000000000000:ℚ) true))

private theorem p487_cap_checked : ∀ j,ClippedCapPowers.Valid (p487_model.capPower j) (p487_model.caps j) (303/100:ℚ) := by
  decide +kernel

private theorem p487_support_checked : ∀ j,((p487_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 26,((p487_model.core.support j).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private def p487_packedTree0 : ScopedClippedTree 26 10 :=
  .split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3143611389829056410641037847581547635702939416961273981842786084202638584049768969590352532136590715508347508718058584472367362327206925653216408243888045388950629686361953036933549572106548647012280850490121202678645331556718357522236267199029504 (-452588558752283991219/125000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3097002594069579268474163716626414996657142748744792936312064777122499849195262885796103021252158209155640099581407483356434827522996156159485509739488303493849069646318401197429775918338644742929826867883129885455993534545302734942087401624244352 (-1783512953092580419/500000000000000000:ℚ) true))

private theorem p487_packedTree0OK : p487_packedTree0.check p487_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false)=true := by
  decide +kernel

private def p487_packedTree1 : ScopedClippedTree 26 10 :=
  .split 0 false
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3139818149165483488588824111269231375678879629382398769266515380878359651097047339607146157822185176365637280839707672800072647501034128444534609675436788336893488679526563594161210647238087316437234829051542672169532339803455398575544814390309120 (-361633948735874806467/100000000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138528513499074477247432721198881176080922618051968857057653055085175843897854371039817236711044139893545671358463624473787303408988603006897776845658776445078071812608030031450882849028775591677240504186713487547662249686214346048134547363066112 (-903713525297076769/250000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095755987933807511870998908495801145857268661430169719835423687792075993884154020140929004145213510964479002094141659870814246784948406856903847506758303379414069062133924370391730505405309240649191223027347079248967544712379129619405922542411904 (-1782795054811916421/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095755987933807511870998908495801145857268661430169719835423687792075993884154020140929004145213510964479002094141659870814246784948406856907359724737536055569471627990620851658711641287997210916235814931848004964244650391199115067758387103916160 (-445698765930026931/125000000000000000:ℚ) true)))

private theorem p487_packedTree1OK : p487_packedTree1.check p487_model (((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true)=true := by
  decide +kernel

private def p487_packedTree2 : ScopedClippedTree 26 10 :=
  .split 1 false p487_packedTree0 p487_packedTree1

private theorem p487_packedTree2OK : p487_packedTree2.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree0OK,p487_packedTree1OK⟩

private def p487_packedTree3 : ScopedClippedTree 26 10 :=
  .split 1 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3096432166272391635744956425759671440884997604470822691602993585624220131735020933308082501848947873456798826133465973785443089086121745336268983818019976438345127146914278304779200020513265168551545130866074564081084953638667597457461096952459394 (-1783184491399520537/500000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3094215832881400214392427715812906794799018821221038927874655909838922385052750163243220366972048762179218347818935934342813528595942805891551959112745242897040541969933641444264126946187733258852439370730629147086623584868527667459373724877648002 (-890954069208922191/250000000000000000:ℚ) true))

private theorem p487_packedTree3OK : p487_packedTree3.check p487_model ((((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true)=true := by
  decide +kernel

private def p487_packedTree4 : ScopedClippedTree 26 10 :=
  .split 0 true p487_packedTree2 p487_packedTree3

private theorem p487_packedTree4OK : p487_packedTree4.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree2OK,p487_packedTree3OK⟩

private def p487_packedTree5 : ScopedClippedTree 26 10 :=
  .split 0 true
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3142246009686199182827565994942363856019551728967173982486801136718411991513061203219527032539812425206387609265084534470526895867099531493402804191446836630736047647057194485391234690963172897491002418690793917284597466500733472977726478515224704 (-22619598863229516387/6250000000000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3112816780080546274546147392914074786475928043423080508964387000388585015320508668335728598547793747405892947478875707065204927360404422086920305425129407029201576199664671069529428977342807494743231764679255675308279679912925338067857299869446274 (-1792620110875627759/500000000000000000:ℚ) true))

private theorem p487_packedTree5OK : p487_packedTree5.check p487_model (((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true)=true := by
  decide +kernel

private def p487_packedTree6 : ScopedClippedTree 26 10 :=
  .split 2 true p487_packedTree4 p487_packedTree5

private theorem p487_packedTree6OK : p487_packedTree6.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree4OK,p487_packedTree5OK⟩

private def p487_packedTree7 : ScopedClippedTree 26 10 :=
  .split 2 true
  (.split 0 false
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138164716008512022871700125201234109316120849213190473082083634947116037253263561498702019917162360976242249243443107656465165146685644016455661532640161900532278304039857762286921434891752028702269083123353670543816842666420809194266331554988294 (-352972182586820129/97656250000000000:ℚ) true))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3095529718240923203834406879626899462458231476275592265205007911478710698919518955862917856330271201110284015148561901754153660334410081972713114555197694438363693798971252514963104114396790534902915948055640518484246773519520607688153739789320320 (-445666204919124433/125000000000000000:ℚ) true)))
  (.leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3138221185755740474150122541659717312140968267937777973923173689241587643203091408814976811884627197396963670314294749599528073172204176024509593586929508349274119247263928207090032829509383533663529629994477892554686958712261164489366402851897608 (-56476565454152199/15625000000000000:ℚ) true))

private theorem p487_packedTree7OK : p487_packedTree7.check p487_model ((((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true)=true := by
  decide +kernel

private def p487_packedTree8 : ScopedClippedTree 26 10 :=
  .split 1 true p487_packedTree6 p487_packedTree7

private theorem p487_packedTree8OK : p487_packedTree8.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree6OK,p487_packedTree7OK⟩

private def p487_packedTree9 : ScopedClippedTree 26 10 :=
  .leaf (![asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)] : Fin 1 → Row 16) (decodeClippedLeaf 16 3124030765446905158932210392381913138359563694176451345389821381254207083240082524022829856439240211029636672565065498097942815884422223082490907600723470905636197488771387623879519901375679890093829079659634620675730528926314182356907769939853576 (-1799078040011602683/500000000000000000:ℚ) true)

private theorem p487_packedTree9OK : p487_packedTree9.check p487_model (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true)=true := by
  decide +kernel

private def p487_packedTree10 : ScopedClippedTree 26 10 :=
  .split 2 false p487_packedTree8 p487_packedTree9

private theorem p487_packedTree10OK : p487_packedTree10.check p487_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨p487_packedTree8OK,p487_packedTree9OK⟩

private theorem p487_tree_checked : p487_tree.check p487_model ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false)=true := by
  rw [show p487_tree=p487_packedTree10 from rfl]
  exact p487_packedTree10OK

private theorem p487_numeric300PositiveNoncyclic303d100To76d25Off21MinTeicagkgckaeGrouped4Support16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts p487_model.core.parameters p X p487_model.core.orders p487_model.core.signs)
    (mainPos : ∀ i,0<signedPair X p487_model.core.signs i (p487_model.core.orders i 0))
    (bank : p487_tree.BanksSound p487_model p X ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false))
    (ranges : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains X p487_model.core.orders p487_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts p487_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,p487_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [p487_model,asRow,Row.eval]
    simp
  exact ScopedClippedTree.sound ⟨hCore,p487_cap_checked,fun j => Fin.elim0 j⟩ ranges p487_tree bank p487_tree_checked

theorem exclude300PositiveNoncyclic303d100To76d25Off21MinTeicagkgckaeGrouped4Support16 {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (p487_model.core.parameters.k:ℝ) (p487_model.core.parameters.A:ℝ)
      (p487_model.core.parameters.d:ℝ) (pairOrbitRow P) p487_model.core.orders p487_model.core.signs)
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) p487_model.core.orders p487_model.core.signs) : False := by
  have hp : 1<p := by linarith only [hL]
  have band : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by
    simpa only [RatInterval.Contains,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using And.intro hL hU
  have hA : (p487_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hk : (1:ℝ)<p487_model.core.parameters.k := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<p487_model.core.parameters.d := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(p487_model.core.parameters.firstTail:ℝ)+(p487_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have exponent := inverseGradientExponent_contains band (by decide +kernel)
  have exponentLo : (25/51 : ℝ)≤1/(p-1) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.1
  have exponentHi : 1/(p-1)≤(100/203 : ℝ) := by
    norm_num [RatInterval.reciprocal,RatInterval.sub,RatInterval.point,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] at exponent
    simpa only [one_div] using exponent.2
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) p487_model.core.signs i (p487_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) ordered.raw i)).trans_le (ordered.main i)
  apply p487_numeric300PositiveNoncyclic303d100To76d25Off21MinTeicagkgckaeGrouped4Support16 p hL hU (pairOrbitRow P) chart mainPos ?_ region
  constructor
  · constructor
    · constructor
      · constructor
        · constructor
          · constructor
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · intro region
              intro j
              let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
              change rowOk _
              fin_cases j
              · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                  congr 1
                  funext i
                  fin_cases i <;> decide +kernel
                rw [h]
                exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · constructor
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
            · constructor
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
              · intro region
                intro j
                let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
                change rowOk _
                fin_cases j
                · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
                  have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                    congr 1
                    funext i
                    fin_cases i <;> decide +kernel
                  rw [h]
                  exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · constructor
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
          · intro region
            intro j
            let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
            change rowOk _
            fin_cases j
            · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
              have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
                congr 1
                funext i
                fin_cases i <;> decide +kernel
              rw [h]
              exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
    · constructor
      · constructor
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
        · intro region
          intro j
          let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
          change rowOk _
          fin_cases j
          · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
            have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
              congr 1
              funext i
              fin_cases i <;> decide +kernel
            rw [h]
            exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
      · intro region
        intro j
        let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
        change rowOk _
        fin_cases j
        · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
          have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
            congr 1
            funext i
            fin_cases i <;> decide +kernel
          rw [h]
          exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)
  · intro region
    intro j
    let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
    change rowOk _
    fin_cases j
    · change rowOk (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
      have h : (asRow (![(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(0:ℚ),(-1681/15000:ℚ),(-1681/15000:ℚ),(10619/15000:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=relative310Escape (41/50:ℚ) (-1681/2500:ℚ) 2 1 := by
        congr 1
        funext i
        fin_cases i <;> decide +kernel
      rw [h]
      exact relative310Escape.sound (41/50:ℚ) (-1681/2500:ℚ) 2 1 (by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_zero,Rat.cast_one] using hEscape)

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000

theorem exclude300PositiveNoncyclic303d100To76d25Off21MinCoverTeicagkgckae {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (hEscape : (41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P)≤0)
    (region : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) : False := by
  exact exclude300PositiveNoncyclic303d100To76d25Off21MinTeicagkgckaeGrouped4Support16 P hL hU ordered floor context hα hβ hEscape region

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.Threshold

theorem solution {p K κ : ℝ} (P : PairSignMatrix) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordered : OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ)
      (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])
    (floor : ∀ i : Fin 3,(27/1000 : ℝ)*lpNorm p (pair (pairOrbitRow P) i)≤lpNorm p (pairOrbitRow P i))
    (context : PairMinimumGradientContext p K κ P)
    (hα : (⟨(254553625000000000000000/290127171680415495340849:ℚ), (110347/120694:ℚ)⟩ : RatInterval).Contains (κ/(2*K-1)))
    (hβ : (⟨(25000/30349:ℚ), (50000/60347:ℚ)⟩ : RatInterval).Contains (1/(2*K-1)))
    (confined : ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false).Contains (pairOrbitRow P) ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]]) :
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) ∧
    0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
  have boff01_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 0 1+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off01MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff10_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 1 0+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off10MinCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff10_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off10MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff12_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 1 2+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off12MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff20_max : 0≤(-41/50 : ℝ)*(pairOrbitRow P) 2 0+(2419/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off20MaxCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  have boff21_min : 0≤(41/50 : ℝ)*(pairOrbitRow P) 2 1+(-1681/2500 : ℝ)*averageOffDiagonal (pairOrbitRow P) := by
    by_contra contrary
    exact exclude300PositiveNoncyclic303d100To76d25Off21MinCoverTeicagkgckae P hL hU ordered floor context hα hβ
      (le_of_lt (lt_of_not_ge contrary)) confined
  exact ⟨boff01_max, boff10_min, boff10_max, boff12_max, boff20_max, boff21_min⟩

#print axioms solution

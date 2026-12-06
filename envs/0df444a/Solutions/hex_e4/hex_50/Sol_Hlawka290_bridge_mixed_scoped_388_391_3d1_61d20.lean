-- Prove2me | solution 1 for Hlawka290.bridge_mixed_scoped_388_391_3d1_61d20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-05T18:23:24.7606+00:00
-- url     : https://prove2.me/submissions/d9896a95-c56a-445e-8b1d-27feb07ace4f

import Definitions.hex_17.hex_66.Def_Hlawka300BridgeAdverseCommon
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option Elab.async false

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem lpNorm_lower_exponent_bound_three {r p : ℝ} (hr : 0<r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm r v≤(3:ℝ)^(1/r-1/p)*lpNorm p v := by
  have hp := hr.trans_le hrp
  have hRatio : 1≤p/r := (le_div_iff₀ hr).mpr (by simpa using hrp)
  have hProduct : r*(p/r)=p := by field_simp
  have hS := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := Finset.univ) (f := fun i ↦ ‖v i‖^r) hRatio
    (fun i _ ↦ Real.rpow_nonneg (norm_nonneg (v i)) _)
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_ofNat,
    ←Real.rpow_mul (norm_nonneg _),hProduct] at hS
  rw [←lpNorm_rpow hr,←lpNorm_rpow hp,←Real.rpow_mul (lpNorm_nonneg r v),hProduct] at hS
  have hRoot := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg r v) _) hS
    (show 0≤1/p by positivity)
  have inverse : p*(1/p)=1 := by field_simp
  have loss : (p/r-1)*(1/p)=1/r-1/p := by field_simp
  rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (lpNorm_nonneg p v) _),
    ←Real.rpow_mul (lpNorm_nonneg r v),
    ←Real.rpow_mul (lpNorm_nonneg p v),←Real.rpow_mul (show (0:ℝ)≤3 by norm_num),
    inverse,loss,Real.rpow_one,Real.rpow_one] at hRoot

theorem lpNorm_decreases_exponent_three {r p : ℝ} (hr : 1≤r) (hrp : r≤p) (v : Fin 3 → ℝ) :
    lpNorm p v≤lpNorm r v := by
  have hr₀ := zero_lt_one.trans_le hr
  have hp := hr₀.trans_le hrp
  by_cases zero : v=0
  · rw [zero,lpNorm_zero hp,lpNorm_zero hr₀]
  have hN := lpNorm_pos hr₀ zero
  have hBound (j : Fin 3) : ‖v j‖/lpNorm r v≤1 := (div_le_one hN).mpr (norm_apply_le_lpNorm hr v j)
  have mass : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^r)=1 := by
    simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hr₀]
    exact div_self (Real.rpow_pos_of_pos hN _).ne'
  have bound : (∑ j : Fin 3,(‖v j‖/lpNorm r v)^p)≤1 :=
    (Finset.sum_le_sum (fun j _ ↦ Real.rpow_le_rpow_of_exponent_ge'
      (div_nonneg (norm_nonneg _) hN.le) (hBound j) hr₀.le hrp)).trans_eq mass
  simp_rw [Real.div_rpow (norm_nonneg _) hN.le, ←Finset.sum_div, ←lpNorm_rpow hp] at bound
  have powers := (div_le_one (Real.rpow_pos_of_pos hN p)).mp bound
  exact (Real.rpow_le_rpow_iff (lpNorm_nonneg p v) hN.le hp).mp powers

end HlawkaSchatten.DiagonalConstruction
end

section
open HlawkaSchatten
open scoped BigOperators

namespace HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false

theorem ordinary_pair_projection {r p b loss : ℝ}
    (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℝ)
    (growth : ∀ i, coefficient i * lpNorm p (P i) ≤ lpNorm r (P i)) :
    ∑ i, coefficient i * lpNorm p (P i) ≤ loss *
      (lpNorm p (pairOrbitRow P 0) + lpNorm p (pairOrbitRow P 1) +
        lpNorm p (pairOrbitRow P 2) + lpNorm p (pairOrbitTotal P)) := by
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hp : 0 < p := hr₀.trans_le hrp
  have loss_exponent : 1 / r - 1 / p ≤ 1 / r - 1 / b :=
    sub_le_sub_left (one_div_le_one_div_of_le hp hpb) _
  have factor := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 3)
    loss_exponent).trans loss_bound
  have bound (v : Fin 3 → ℝ) : lpNorm r v ≤ loss * lpNorm p v :=
    (lpNorm_lower_exponent_bound_three hr₀ hrp v).trans
      (mul_le_mul_of_nonneg_right factor (lpNorm_nonneg p v))
  have ordinary_bound := ordinary (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2)
  have deficit : 0 ≤ hlawkaDeficit r 1 (pairOrbitRow P 0) (pairOrbitRow P 1) (pairOrbitRow P 2) := by
    unfold hlawkaDeficit
    simp only [tripleGap, pairGapSum, pairGap] at ordinary_bound
    linarith only [ordinary_bound]
  rw [pair_orbit_cost_eq_deficit] at deficit
  simp only [pairOrbitCost] at deficit
  have mass : ∑ i, coefficient i * lpNorm p (P i) ≤ pairOrbitMass r P :=
    Finset.sum_le_sum (fun i _ ↦ growth i)
  simp only [pairOrbitMass, Fin.sum_univ_three] at mass ⊢
  simp only [mul_add]
  linarith only [mass, deficit, bound (pairOrbitRow P 0), bound (pairOrbitRow P 1),
    bound (pairOrbitRow P 2), bound (pairOrbitTotal P)]

end HlawkaSchatten.DiagonalConstruction

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def ordinaryPairProjectionRow (coefficient : Fin 3 → ℚ) (loss : ℚ) : Row 16 :=
  asRow ((fun t ↦ coefficient 0 * pairNormForm 0 t) +
    (fun t ↦ coefficient 1 * pairNormForm 1 t) + (fun t ↦ coefficient 2 * pairNormForm 2 t) -
    (fun t ↦ loss * (rowForm 0 + rowForm 1 + rowForm 2 + totalNormForm) t))

theorem ordinaryPairProjectionRow.sound {r p b : ℝ} (hr : 1 ≤ r) (hrp : r ≤ p) (hpb : p ≤ b)
    (ordinary : HasHlawkaConstant (lpNorm r : (Fin 3 → ℝ) → ℝ) 1)
    (P : PairSignMatrix) (coefficient : Fin 3 → ℚ) (loss : ℚ)
    (loss_bound : (3 : ℝ) ^ (1 / r - 1 / b) ≤ loss)
    (growth : ∀ i, (coefficient i : ℝ) * lpNorm p (P i) ≤ lpNorm r (P i)) :
    (ordinaryPairProjectionRow coefficient loss).eval (chartPoint p (pairOrbitRow P)) ≤
      (ordinaryPairProjectionRow coefficient loss).bound := by
  have projection := ordinary_pair_projection hr hrp hpb ordinary loss_bound P
    (fun i ↦ (coefficient i : ℝ)) growth
  rw [Fin.sum_univ_three] at projection
  simp only [ordinaryPairProjectionRow, asRow_eval, asRow_bound, dot_sub, dot_add, dot_mul_const,
    dot_pairNorm, dot_row, dot_totalNorm, pairOrbit_pair_eq, pairOrbit_total_eq, Rat.cast_zero]
  exact sub_nonpos.mpr projection

end HlawkaSchatten.MiddlePrimal
end

section
open scoped BigOperators
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SupportCertificate.PackedValid {n : ℕ} (s : SupportCertificate n) : Prop :=
  (∀ i, |s.weights i| ≤ 1 ∧
    (s.weights i ≠ 0 → (s.cells i).Valid |s.weights i| ∧ (s.cells i).base.shift ≤ 0)) ∧
  (List.ofFn s.powers).sum ≤ 1

instance instPackedSupportValid {n : ℕ} (s : SupportCertificate n) :
    Decidable s.PackedValid := by
  unfold SupportCertificate.PackedValid
  infer_instance

theorem packedSupportCertificate_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {coefficients : Fin 3 → ℤ}
    (h : (packedSupportCertificate grid hn q coefficients).PackedValid) :
    (packedSupportCertificate grid hn q coefficients).Valid grid q := by
  let s := packedSupportCertificate grid hn q coefficients
  refine ⟨fun i => ⟨(h.1 i).1, ?_⟩, ?_⟩
  · by_cases hz : s.weights i = 0
    · refine Or.inl ⟨hz, ?_⟩
      change (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q) = 0
      rw [if_pos hz]
    · have checked := (h.1 i).2 hz
      refine Or.inr ⟨checked.1, checked.2, ?_⟩
      change supportPowerUpper grid (s.cells i) q ≤
        (if s.weights i = 0 then 0 else supportPowerUpper grid (s.cells i) q)
      rw [if_neg hz]
  · simpa only [List.sum_ofFn] using h.2

theorem decodeChartSupport_valid_of_packed {n : ℕ} {grid : PowerGrid n} {hn : 0 < n}
    {q : ℚ} {word index : ℕ}
    (h : (decodeChartSupport grid hn q word index).witness.PackedValid) :
    (decodeChartSupport grid hn q word index).witness.Valid grid q := by
  exact packedSupportCertificate_valid_of_packed h

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP301D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234893413842, 10234893413845), (10471591662499, 10471591662502), (10710080951964, 10710080951967),
  (10950347798756, 10950347798759), (11192379018447, 11192379018450), (11436161714769, 11436161714772), (11681683269281, 11681683269284),
  (11928931331538, 11928931331541), (12177893809740, 12177893809743), (12428558861840, 12428558861843), (12680914887063, 12680914887066),
  (12934950517829, 12934950517832), (13190654612051, 13190654612054), (13448016245777, 13448016245780), (13707024706173, 13707024706176),
  (13967669484812, 13967669484815), (14229940271256, 14229940271259), (14493826946924, 14493826946927), (14759319579218, 14759319579221),
  (15026408415895, 15026408415898), (15295083879679, 15295083879682), (15565336563095, 15565336563098), (15837157223514, 15837157223517),
  (16110536778393, 16110536778396), (16385466300714, 16385466300717), (16661937014596, 16661937014599), (16939940291080, 16939940291083),
  (17219467644079, 17219467644082), (17500510726480, 17500510726483), (17783061326394, 17783061326397), (18067111363546, 18067111363549),
  (18352652885799, 18352652885802), (18639678065804, 18639678065807), (18928179197773, 18928179197776), (19218148694369, 19218148694372),
  (19509579083697, 19509579083700), (19802463006416, 19802463006419), (20096793212937, 20096793212940), (20392562560728, 20392562560731),
  (20689764011703, 20689764011706), (20988390629704, 20988390629707), (21288435578066, 21288435578069), (21589892117262, 21589892117265),
  (21892753602626, 21892753602629), (22197013482151, 22197013482154), (22502665294353, 22502665294356), (22809702666210, 22809702666213),
  (23118119311163, 23118119311166), (23427909027179, 23427909027182), (23739065694873, 23739065694876), (24051583275694, 24051583275697),
  (24365455810156, 24365455810159), (24680677416136, 24680677416139), (24997242287209, 24997242287212), (25315144691042, 25315144691045),
  (25634378967834, 25634378967837), (25954939528798, 25954939528801), (26276820854690, 26276820854693), (26600017494377, 26600017494380),
  (26924524063455, 26924524063458), (27250335242891, 27250335242894), (27577445777719, 27577445777722), (27905850475762, 27905850475765),
  (28235544206389, 28235544206392)
]

def supportGrid310SharedP301D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP301D100N64[i.val]!⟩

theorem supportGridValid310SharedP301D100N64 : supportGrid310SharedP301D100N64.Valid (301/201:ℚ) (301/201:ℚ) := by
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

private def localReplay91_supportWords : Array ℕ := #[337348960124289857139896231751737221336529391452570807555515994731961112912084383797000326633171364577976613854585453852023996140445120452986781971740599504842250051188207459348066504795899036092604759943679408425729733787535413107511054384602277520720684571404318568313174423455656296457787369710310568027153455095452957669579017771903201101257045966495103500916589948236679742702073853606491488250320215580141355,
  335324925586094781223753885011606800844642654843343014280449737730118291524244845623344150044698084174673617944011514868812278534724162283974879783638624205298722242298656582243553095973208383422639012690941719974022411803182222564928806012317014340326414857143469596204277207337479279309658197001834566924273426849913507550748097004182488334487020392729686083885979259129762769654855747996895391123038593999334822,
  258367552250590163230734399660726038734392968614817191598468474803543995295680579438927320463007273724769458898894012532824940362055793777271414717869732286625002801760443899086910704716962762991491075834861378293046752593008579104387475833771482867380714795961733696052537200818847863602678858082443777788733725829790575517166111152164035624386248920701968013523294944931241493637206338451649787434392299613341281,
  217856407752697416188691051449374961696587598433759145185199103771683530111617]

private def localReplay91_model : ClippedChartReplay 64 51 10 0 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay91_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1626545677/312500000000:ℚ),(6497733113/1250000000000:ℚ)⟩⟩,⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(622574873059/625000000000:ℚ),(9061642753/250000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9703209677687/10000000000000:ℚ),(348604718787/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(19531250001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(19531250001/10000000000000:ℚ),(19531250001/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay91_tree : ClippedChartTree 51 10 0 :=
  .split 0 false
  (.split 2 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3090196270431079864081116171574795194048028884661384084607922054316279507517017531665643951806462557069302086081572992674915170771904542223190097219447510876517941480457335498907763926439235536054107952700605613034124372513448769440227725704179842 (-889796649569612817/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3090308688986909173929562151972419736499926701604714304301787937494510640735413706273204374013397105368865444089743721139764658503309918023642001927144321988085811747748944300028122187117697215039471475099683389124798386635058687094408411665838210 (-889829030212986777/250000000000000000:ℚ) true)))
  (.order 0))
  (.order 2))
  (.order 1))
  (.leaf (decodeClippedLeaf 16 3067339957911844621706208457976776151078652395395342533710764630518010933243566542833069378134801302868155119697058296090568054187338781733431347423894024636633476025831826866916520406889867811043576629384448887000702182443785246781867506568568962 (-883215369910452213171/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3065543162444566486352026248208988041516825718956202710057694930635551917070921030501565788147453893514584185031048249982362138311760206415512764493449893994843047945641570875519368925895357388659312314772209134132716066828913691555399560214167682 (-88269800393238363/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3076525460356313156141944855124008635687172429020257788306132113511756900727746509233769094871769335246167731887715183507964215476368872656980113622289297817765099097644083076665153807348959881723500540969258226760631311454161024357912085953228930 (-221465066568173037753/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3025586909240730224002507853782759400928539565565946316806692228747933877232362247747949815274119050310489889308460719235655213980633951014837488937086188656752933472801762429273812834070672159644641906932245324703867013541805834281084370157613186 (-69695433606641153307/20000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3087091554351564605212498671634677362201141401963574303277688730739780806001944713709342839202155416442391538537961042305451843945440842466227376957844515617663418312546474818463379294104901823891446753398058433129845724273268857879985884473954432 (-44445134209517619/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082378440259430478984948011320631590624641292044384852148169529702214634877721302749129002031327017319747513797563719327240795809820086997786355431535063884665787557192780590911746613423583932620444598679640841337344312291376747548480723308310658 (-14200729278703480809/4000000000000000000:ℚ) true))

private theorem localReplay91_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay91_model.capPower j) (localReplay91_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay91_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤51) (j : Fin n) :
    Fin 51 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay91_supportThrough32 : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay91_model.core.support (localReplay91_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_supportThrough51 : ∀ j : Fin 19,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 19,((localReplay91_model.core.support (localReplay91_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay91_support_checked : ∀ j,((localReplay91_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay91_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay91_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h51 : j.val<51
  · let offset : Fin 19 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay91_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay91_supportThrough51 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay91_tree_checked : localReplay91_tree.check localReplay91_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed388Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay91_model.core.parameters p X localReplay91_model.core.orders localReplay91_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay91_model.core.signs i (localReplay91_model.core.orders i 0))
    (bank : ∀ j,(localReplay91_model.bank j).eval (chartPoint p X)≤(localReplay91_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay91_model.core.orders localReplay91_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay91_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay91_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay91_model,asRow,Row.eval]
    simp
  exact localReplay91_tree.sound ⟨hCore,localReplay91_cap_checked,bank⟩ ranges localReplay91_tree_checked

theorem exclude300Mixed388Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (388:Fin 409)).1 (representativePattern (388:Fin 409)).2) : False := by
  rw [show representativePattern (388:Fin 409)=(localReplay91_model.core.orders,localReplay91_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay91_model.core.parameters.k:ℝ) (localReplay91_model.core.parameters.A:ℝ)
      (localReplay91_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay91_model.core.orders localReplay91_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay91_model.core.orders localReplay91_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay91_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay91_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay91_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay91_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay91_model.core.parameters.firstTail:ℝ)+(localReplay91_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay91_model.core.signs i (localReplay91_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed388Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay92_anchorFacts :
    (3427/3125 : ℝ)<cyclicRatio (301/100 : ℝ) (8723/10000 : ℝ) ∧
    scalarEnvelope (301/100 : ℝ) (418803/500000 : ℝ)<cyclicRatio (301/100 : ℝ) (8723/10000 : ℝ) ∧
    (138841/200000 : ℝ)*(3:ℝ)^(1/(301/100 : ℝ))≤1 := by
  let v0 : ℝ := (301/100 : ℝ)
  have h0 : (⟨(301/100:ℚ), (301/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (301/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (8723/10000 : ℝ)
  have h8 : (⟨(8723/10000:ℚ), (8723/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8723/10000:ℚ)
  let v10 : ℝ := (1277/10000 : ℝ)
  have h10 : (⟨(1277/10000:ℚ), (1277/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1277/10000:ℚ)
  let v12 : ℝ := (11277/10000 : ℝ)
  have h12 : (⟨(11277/10000:ℚ), (11277/10000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11277/10000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/301:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (418803/500000 : ℝ)
  have h16 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (418803/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(265133293987/400000000000:ℚ), (3314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8723/10000:ℚ) (6628332349675,6628332349678)) (right:=powerIntervalFromScaled (8723/10000:ℚ) (6628332349675,6628332349678)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(10200104123/5000000000000:ℚ), (20400208249/10000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1277/10000:ℚ) (20400208246,20400208249)) (right:=powerIntervalFromScaled (1277/10000:ℚ) (20400208246,20400208249)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(10069555500567/1250000000000:ℚ), (80556444004539/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80556444004536,80556444004539)) (right:=powerIntervalFromScaled (2:ℚ) (80556444004536,80556444004539)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(586610370883/1000000000000:ℚ), (5866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (5866103708830,5866103708833)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (5866103708830,5866103708833)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(1065133293987/400000000000:ℚ), (13314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(10200104123/2500000000000:ℚ), (20400208249/5000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(20149311105257/2500000000000:ℚ), (80597244421037/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(1586610370883/1000000000000:ℚ), (15866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(1586610370883/2000000000000:ℚ), (7933051854417/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(3461388108187/2500000000000:ℚ), (865347027047/625000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1065133293987/400000000000:ℚ) (13845552432748,13845552432751)) (right:=powerIntervalFromScaled (13314166174839/5000000000000:ℚ) (13845552432749,13845552432752)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000841190559/2500000000000:ℚ), (31255257441/15625000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (20149311105257/2500000000000:ℚ) (20003364762236,20003364762239)) (right:=powerIntervalFromScaled (80597244421037/10000000000000:ℚ) (20003364762237,20003364762240)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9259583651767/10000000000000:ℚ), (9259583651771/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1586610370883/2000000000000:ℚ) (9259583651767,9259583651770)) (right:=powerIntervalFromScaled (7933051854417/10000000000000:ℚ) (9259583651768,9259583651771)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7223751041857/5000000000000:ℚ), (7223751041861/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7202479802603/5000000000000:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14404959605206,14404959605209)) (right:=powerIntervalFromScaled (3:ℚ) (14404959605206,14404959605209)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(1624447294679/1000000000000:ℚ), (3248894589359/2000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1353706078899/2500000000000:ℚ), (5414824315599/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(1955438160339/5000000000000:ℚ), (1955438160341/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2776248958139/5000000000000:ℚ), (2776248958143/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(740416348229/10000000000000:ℚ), (740416348233/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3044561839659/5000000000000:ℚ), (3044561839661/5000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(2741614572001/2500000000000:ℚ), (2741614572007/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(81197/500000:ℚ), (81197/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(740416348229/5000000000000:ℚ), (740416348233/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(5483198756603/5000000000000:ℚ), (10966397513267/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (2741614572001/2500000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(10966397513267/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14404959605209/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(8723/10000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num] using ((by norm_num : (3427/3125 : ℝ)<(2741614572001/2500000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (10966397513267/10000000000000 : ℝ)<(2741614572001/2500000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(138841/200000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay92_rateCell0 (p : ℝ) (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ)) :
    0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (8723/10000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (8723/10000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (8723/10000 : ℝ) := by
  have hpI : (⟨(301/100:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (8723/10000 : ℝ)
  have h6 : (⟨(8723/10000:ℚ), (8723/10000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (8723/10000:ℚ)
  let v8 : ℝ := (1277/10000 : ℝ)
  have h8 : (⟨(1277/10000:ℚ), (1277/10000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1277/10000:ℚ)
  let v10 : ℝ := (11277/10000 : ℝ)
  have h10 : (⟨(11277/10000:ℚ), (11277/10000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (11277/10000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(50/151:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (418803/500000 : ℝ)
  have h14 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (418803/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/301 : ℝ)
  have h18 : (⟨(100/301:ℚ), (100/301:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/301:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45451:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(418803/500000:ℚ), (418803/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3309641390411/5000000000000:ℚ), (3314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (8723/10000:ℚ) (6619282780822,6628332349678)) (right:=powerIntervalFromScaled (8723/10000:ℚ) (6619282780822,6628332349678)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(19984648299/10000000000000:ℚ), (20400208249/10000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (1277/10000:ℚ) (19984648299,20400208249)) (right:=powerIntervalFromScaled (1277/10000:ℚ) (19984648299,20400208249)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(10069555500567/1250000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (80556444004536,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (80556444004536,81116758383204)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2927858870373/5000000000000:ℚ), (5866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (5855717740746,5866103708833)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (5855717740746,5866103708833)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13309641390411/5000000000000:ℚ), (13314166174839/5000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(19984648299/5000000000000:ℚ), (20400208249/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(40298206650567/5000000000000:ℚ), (40578779399851/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7927858870373/5000000000000:ℚ), (15866103708833/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7927858870373/10000000000000:ℚ), (7933051854417/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6914543253321/5000000000000:ℚ), (865347027047/625000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13309641390411/5000000000000:ℚ) (13829086506642,13843989007943)) (right:=powerIntervalFromScaled (13314166174839/5000000000000:ℚ) (13830643076866,13845552432752)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957426636629/10000000000000:ℚ), (20049458589153/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40298206650567/5000000000000:ℚ) (19957426636629,20003296232112)) (right:=powerIntervalFromScaled (40578779399851/5000000000000:ℚ) (20003330458458,20049458589153)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(4628784739769/5000000000000:ℚ), (1852388514147/2000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7927858870373/10000000000000:ℚ) (9257569479538,9259934555807)) (right:=powerIntervalFromScaled (7933051854417/10000000000000:ℚ) (9259583651768,9261942570735)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14414323107411/10000000000000:ℚ), (1449803541219/1000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14387560751037/10000000000000:ℚ), (14404959605209/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14404959605209)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14404959605209)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(126756658273/78125000000:ℚ), (3248894589359/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(2704142043157/5000000000000:ℚ), (5414824315599/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(30516817317/78125000000:ℚ), (3915532897273/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(550196458781/1000000000000:ℚ), (5585676892589/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(147611485853/2000000000000:ℚ), (371215260231/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-136621877543/1000000000000:ℚ), (-1366218775429/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨8723, 5000, -1⟩ ⟨8723, 5000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-905575210593/10000000000000:ℚ), (-904338841503/10000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2734837135991/10000000000000:ℚ), (-680514978231/2500000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-16052960781/156250000000:ℚ), (-1022241977897/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9790507767407/10000000000000:ℚ), (9793906818773/10000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13309641390411, 10000000000000, 1⟩ ⟨13314166174839, 10000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10821296308757/10000000000000:ℚ), (-1351593718163/1250000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20580715159437/10000000000000:ℚ), (-5145178789859/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨1277, 1250, -3⟩ ⟨1277, 1250, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-41985087517/10000000000000:ℚ), (-2056491771/500000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-41985087517/5000000000000:ℚ), (-2056491771/250000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(2233498881507/400000000000:ℚ), (11245170473897/2000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(55753501862641/10000000000000:ℚ), (11228718539729/2000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(167818040606549/10000000000000:ℚ), (42388412487477/2500000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10339027139833/5000000000000:ℚ), (21037369158899/10000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(652146579857/312500000000:ℚ), (2093807342651/1000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨40298206650567, 40000000000000, 3⟩ ⟨40578779399851, 40000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-65004786711/2500000000000:ℚ), (6747144139/400000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(41206644481/2500000000000:ℚ), (86686570689/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(64383776863/10000000000000:ℚ), (67884823857/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(2213982877/625000000000:ℚ), (18959134599/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6084467102727/10000000000000:ℚ), (47608182683/78125000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(8770347475511/10000000000000:ℚ), (8834881516137/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(527636529923/500000000000:ℚ), (1373746864029/1250000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(1851022283279/2000000000000:ℚ), (9709512621489/10000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9290535142427/10000000000000:ℚ), (9747430890687/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(3027161432551/10000000000000:ℚ), (3119978634841/10000000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(29777560136723/10000000000000:ℚ), (3219990445793/1000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1772074561277/10000000000000:ℚ), (-443018640319/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨418803, 250000, -1⟩ ⟨418803, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-129939664453/1250000000000:ℚ), (-518838422319/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-627868458637/2000000000000:ℚ), (-78085182559/250000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(201/100:ℚ), (101/50:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(3495508473403/5000000000000:ℚ), (7003416533349/10000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (418803/500000:ℚ) (6991016946806,7003416533349)) (right:=powerIntervalFromScaled (418803/500000:ℚ) (6991016946806,7003416533349)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-627868458637/2000000000000:ℚ), (-78085182559/250000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7927858870373/5000000000000:ℚ), (7933051854417/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-247492918999/1250000000000:ℚ), (-1968603861211/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-232202097541/1000000000000:ℚ), (-1157736410749/5000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7927858870373, 5000000000000, -1⟩ ⟨7933051854417, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(167764734753/5000000000000:ℚ), (353417114199/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(81197/500000:ℚ), (81197/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(75168686903/500000000000:ℚ), (188010487729/1250000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(630532741/125000000000:ℚ), (5315689921/1000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(630532741/125000000000:ℚ), (5315689921/1000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(54472876889/10000000000000:ℚ), (13780076943/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(54472876889/5000000000000:ℚ), (13780076943/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(1143920936741/2500000000000:ℚ), (4879207988071/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (418803/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(1449803541219/1000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(1852388514147/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (29777560136723/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(4879207988071/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(418803/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (1449803541219/1000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (1852388514147/2000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(29777560136723/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(8723/10000 : ℝ)|=(1277/10000 : ℝ) by norm_num, show |(2:ℝ)-(8723/10000 : ℝ)|=(11277/10000 : ℝ) by norm_num, show (1:ℝ)/(301/100 : ℝ)=(100/301 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (4879207988071/10000000000000 : ℝ)≤(29777560136723/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary301d100To151d50 (p : ℝ) (ha : (301/100 : ℝ)≤p) (hb : p≤(151/50 : ℝ)) :
    1<affineFrameK (301/100 : ℝ) (3427/3125 : ℝ) (0 : ℝ) p ∧ affineFrameK (301/100 : ℝ) (3427/3125 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (138841/200000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (301/100 : ℝ) (151/50 : ℝ),
      0<affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (8723/10000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (8723/10000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (301/100 : ℝ) (418803/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (8723/10000 : ℝ) := by
    intro x hx
    exact localReplay92_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay92_anchorFacts.1 localReplay92_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(301/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(138841/200000 : ℝ))).trans localReplay92_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP151D50N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234502594013, 10234502594016), (10470798066040, 10470798066043), (10708872646553, 10708872646556),
  (10948712876500, 10948712876503), (11190305595822, 11190305595825), (11433637932558, 11433637932561), (11678697292496, 11678697292499),
  (11925471349342, 11925471349345), (12173948035360, 12173948035363), (12424115532472, 12424115532475), (12675962263775, 12675962263778),
  (12929476885461, 12929476885464), (13184648279106, 13184648279109), (13441465544312, 13441465544315), (13699917991687, 13699917991690),
  (13959995136126, 13959995136129), (14221686690400, 14221686690403), (14484982559013, 14484982559016), (14749872832327, 14749872832330),
  (15016347780938, 15016347780941), (15284397850281, 15284397850284), (15554013655465, 15554013655468), (15825185976315, 15825185976318),
  (16097905752616, 16097905752619), (16372164079545, 16372164079548), (16647952203286, 16647952203289), (16925261516813, 16925261516816),
  (17204083555843, 17204083555846), (17484409994933, 17484409994936), (17766232643732, 17766232643735), (18049543443372, 18049543443375),
  (18334334462993, 18334334462996), (18620597896389, 18620597896392), (18908326058786, 18908326058789), (19197511383726, 19197511383729),
  (19488146420070, 19488146420073), (19780223829095, 19780223829098), (20073736381705, 20073736381708), (20368676955732, 20368676955735),
  (20665038533324, 20665038533327), (20962814198430, 20962814198433), (21261997134366, 21261997134369), (21562580621459, 21562580621462),
  (21864558034771, 21864558034774), (22167922841898, 22167922841901), (22472668600837, 22472668600840), (22778788957923, 22778788957926),
  (23086277645832, 23086277645835), (23395128481641, 23395128481644), (23705335364961, 23705335364964), (24016892276111, 24016892276114),
  (24329793274362, 24329793274365), (24644032496224, 24644032496227), (24959604153793, 24959604153796), (25276502533141, 25276502533144),
  (25594721992752, 25594721992755), (25914256962015, 25914256962018), (26235101939745, 26235101939748), (26557251492760, 26557251492763),
  (26880700254490, 26880700254493), (27205442923632, 27205442923635), (27531474262836, 27531474262839), (27858789097433, 27858789097436),
  (28187382314194, 28187382314197)
]

def supportGrid310SharedP151D50N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP151D50N64[i.val]!⟩

theorem supportGridValid310SharedP151D50N64 : supportGrid310SharedP151D50N64.Valid (151/101:ℚ) (151/101:ℚ) := by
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

private def localReplay427_supportWords : Array ℕ := #[856231702578968308844645296034777624132605049588215572339722199033719464218968581462023791243876719417337504693520198362508912170255047499475028725600289960764629586015607210076025932317620242605728887218857425747686042240233920854735195759696356409888158108956231056086012989807037254550578744266552595685097198851481287568624676582259687082820996461441931159183132964870837963402319677735327329039596340173080611,
  487068245314361914875116350778268092714273123775197011712267670013608144935064511316485484097821414954859657961546578620238165174334776937729390203481475701697063674926188970507296715004381004828483321587253664722193632136604259451069825600693723794481615836463166799502629689737708891239450830763420290247603493090457947321755096394341768727612554659711087084422024563893659205821459559010367916649674936524879346,
  263290920926146685541950032586836731668917110207621662593188969301978494408078022560015542739766790922722186711077059407527341398720119497641548615390196814549573529413055551755534541714575277925888830968545915639379423396754299970327426195497817360952936029158839968439295996672954073244674746795407739488021823886409751253546990625247494116759851981337635700962764507898374355317272288593777741326562816485630787,
  11243379004671175631923336752835409297685350684528395359906636823524189566578431255278532504119991688909]

private def localReplay427_model : ClippedChartReplay 64 52 7 0 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay427_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9705458564179/10000000000000:ℚ),(345475894233/2500000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay427_tree : ClippedChartTree 52 7 0 :=
  .split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3108012996620284173875986761029574376452101257591610360739085262403709541940302293824226608361770025045435797818983925266095700783627255771224973038351289814701650778672936859452832685439266774057816334021481343502188917515765257339276952575299714 (-894926831275228761/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3078328975931887529242818114022874627736598697506893399199302455408304256312006208020977298435020706998730240125861133343028379067179993732223834778669602309117783309399903876626621113968891781216991268295426225891699044748777895567892379340574850 (-221594896702726736241/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3085471148703580776211591271477513998855758054598895148823218909087341162964720076225409450828265125835080996968730212908284563544924340353962434511989117802514655093809339522130043532338340884509754393151967175917064407295872412215851072231374976 (-111054512421510089313/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3098555225602116653277013990384351352899727952470163891425204047216785854787817144338794905663654184337958775613977169545207888627613741689935196344027019734617957899199253419882453018667598488688892901148467971082835768539028084614076097383010434 (-178440711290699171403/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3008468032437017059741332605118497993395141992240811235907205068530104815275381508322177600908494443734569489978111099940392818628349665525390265753187484291446538731551474824290311053604786496571936316520131069171101155696388789755282751486697602 (-216565921150959706179/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3063093969487051871885633360423326280781787509490251632755340049380950872728340643091848519752169221747060480272287834230655274646859727691716974342212268915416222357802408827722593896660776540659021703075355609610549291750304763838035065034432640 (-220498193953932278487/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3094275766870502212554558557988261884614422238172195080894415053751596855917137252603225982189355262566582111525818537067736759638548293006890785631825907929335928300842983187466487131190952603079758169251355003194205277382000373055662676288602242 (-111371414334570542619/31250000000000000000:ℚ) true))

private theorem localReplay427_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay427_model.capPower j) (localReplay427_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay427_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤52) (j : Fin n) :
    Fin 52 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay427_supportThrough32 : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay427_model.core.support (localReplay427_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_supportThrough52 : ∀ j : Fin 20,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 20,((localReplay427_model.core.support (localReplay427_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay427_support_checked : ∀ j,((localReplay427_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay427_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay427_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h52 : j.val<52
  · let offset : Fin 20 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay427_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay427_supportThrough52 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay427_tree_checked : localReplay427_tree.check localReplay427_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed388Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay427_model.core.parameters p X localReplay427_model.core.orders localReplay427_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay427_model.core.signs i (localReplay427_model.core.orders i 0))
    (bank : ∀ j,(localReplay427_model.bank j).eval (chartPoint p X)≤(localReplay427_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay427_model.core.orders localReplay427_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay427_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay427_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay427_model,asRow,Row.eval]
    simp
  exact localReplay427_tree.sound ⟨hCore,localReplay427_cap_checked,bank⟩ ranges localReplay427_tree_checked

theorem exclude300Mixed388Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (388:Fin 409)).1 (representativePattern (388:Fin 409)).2) : False := by
  rw [show representativePattern (388:Fin 409)=(localReplay427_model.core.orders,localReplay427_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay427_model.core.parameters.k:ℝ) (localReplay427_model.core.parameters.A:ℝ)
      (localReplay427_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay427_model.core.orders localReplay427_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay427_model.core.orders localReplay427_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay427_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay427_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay427_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay427_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay427_model.core.parameters.firstTail:ℝ)+(localReplay427_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay427_model.core.signs i (localReplay427_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed388Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay428_anchorFacts :
    (22001/20000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    scalarEnvelope (151/50 : ℝ) (416757/500000 : ℝ)<cyclicRatio (151/50 : ℝ) (86937/100000 : ℝ) ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/(151/50 : ℝ))≤1 := by
  let v0 : ℝ := (151/50 : ℝ)
  have h0 : (⟨(151/50:ℚ), (151/50:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (151/50:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86937/100000 : ℝ)
  have h8 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v10 : ℝ := (13063/100000 : ℝ)
  have h10 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v12 : ℝ := (113063/100000 : ℝ)
  have h12 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (416757/500000 : ℝ)
  have h16 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(3276182197691/5000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6552364395382,6552364395385)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(21401767367/10000000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (21401767367,21401767370)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(81116758383201/10000000000000:ℚ), (20279189595801/2500000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81116758383204)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(5769749448919/10000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5769749448919,5769749448922)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(13276182197691/5000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(21401767367/5000000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(16231912383587/2000000000000:ℚ), (10144945239743/1250000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(15769749448919/10000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7884874724459/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2763513043147/2000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13276182197691/5000000000000:ℚ) (13817565215735,13817565215738)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13817565215735,13817565215738)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(80013975761/40000000000:ℚ), (10001746970127/5000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (16231912383587/2000000000000:ℚ) (20003493940250,20003493940253)) (right:=powerIntervalFromScaled (10144945239743/1250000000000:ℚ) (20003493940251,20003493940254)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(9243279636481/10000000000000:ℚ), (1848655927297/2000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7884874724459/10000000000000:ℚ) (9243279636481,9243279636484)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9243279636485)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14476858714201/10000000000000:ℚ), (452401834819/312500000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14387560751037/10000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14387560751037,14387560751040)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(2033375976493/1250000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2711167968657/5000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3924234011313/10000000000000:ℚ), (3924234011317/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(172598165181/312500000000:ℚ), (5523141285799/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(151344072703/2000000000000:ℚ), (756720363519/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6075765988683/10000000000000:ℚ), (6075765988687/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(1100056231461/1000000000000:ℚ), (1375070289329/1250000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(151344072703/1000000000000:ℚ), (756720363519/5000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(1375062110343/1250000000000:ℚ), (11000496882803/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (1100056231461/1000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(11000496882803/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(44961127347/31250000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86937/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using ((by norm_num : (22001/20000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (11000496882803/10000000000000 : ℝ)<(1100056231461/1000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay428_rateCell0 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86937/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86937/100000 : ℝ) := by
  have hpI : (⟨(151/50:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86937/100000 : ℝ)
  have h6 : (⟨(86937/100000:ℚ), (86937/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86937/100000:ℚ)
  let v8 : ℝ := (13063/100000 : ℝ)
  have h8 : (⟨(13063/100000:ℚ), (13063/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13063/100000:ℚ)
  let v10 : ℝ := (113063/100000 : ℝ)
  have h10 : (⟨(113063/100000:ℚ), (113063/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113063/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(100/303:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (416757/500000 : ℝ)
  have h14 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (416757/500000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (50/151 : ℝ)
  have h18 : (⟨(50/151:ℚ), (50/151:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (50/151:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (50/45753:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(416757/500000:ℚ), (416757/500000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(6543198389003/10000000000000:ℚ), (1310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) (right:=powerIntervalFromScaled (86937/100000:ℚ) (6543198389003,6552364395385)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(2621320243/1250000000000:ℚ), (2140176737/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) (right:=powerIntervalFromScaled (13063/100000:ℚ) (20970561944,21401767370)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(81116758383201/10000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81116758383201,81680970056577)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(2879626010211/5000000000000:ℚ), (2884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (5759252020422,5769749448922)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(26543198389003/10000000000000:ℚ), (5310472879077/2000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(2621320243/625000000000:ℚ), (2140176737/500000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(81158699507089/10000000000000:ℚ), (81723773591317/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(7879626010211/10000000000000:ℚ), (7884874724461/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(6900627263983/5000000000000:ℚ), (6908782607869/5000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26543198389003/10000000000000:ℚ) (13801254527966,13815985599166)) (right:=powerIntervalFromScaled (5310472879077/2000000000000:ℚ) (13802827252304,13817565215738)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19957704462021/10000000000000:ℚ), (400988685783/200000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (81158699507089/10000000000000:ℚ) (19957704462021,20003423556086)) (right:=powerIntervalFromScaled (81723773591317/10000000000000:ℚ) (20003458357562,20049434289150)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(1848248355629/2000000000000:ℚ), (902898477/976562500:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7879626010211/10000000000000:ℚ) (9241241778145,9243648743460)) (right:=powerIntervalFromScaled (7884874724461/10000000000000:ℚ) (9243279636482,9245680404480)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(14443720113069/10000000000000:ℚ), (14527254930719/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(7185148774113/5000000000000:ℚ), (44961127347/31250000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14387560751040)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(324949790339/200000000000:ℚ), (16267007811949/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(5415829838983/10000000000000:ℚ), (5422335937317/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(391952544057/1000000000000:ℚ), (3928871774903/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5472745069281/10000000000000:ℚ), (5556279886931/10000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(73664023/976562500:ℚ), (151751644371/2000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-1399864675791/10000000000000:ℚ), (-139986467579/1000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86937, 50000, -1⟩ ⟨86937, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-458621173001/5000000000000:ℚ), (-183191845829/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-2779244308387/10000000000000:ℚ), (-2766196872017/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-1047064587943/10000000000000:ℚ), (-1041789285061/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9761884406687/10000000000000:ℚ), (976533705169/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨26543198389003, 20000000000000, 1⟩ ⟨5310472879077, 4000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-10812401639633/10000000000000:ℚ), (-2700918422937/2500000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-20353863794837/10000000000000:ℚ), (-5088465948709/2500000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13063, 12500, -3⟩ ⟨13063, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-21780432901/5000000000000:ℚ), (-853663923/200000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-21780432901/2500000000000:ℚ), (-853663923/100000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(28112926184737/5000000000000:ℚ), (56616934100123/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(5613873063787/1000000000000:ℚ), (56531567707823/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(169538966526367/10000000000000:ℚ), (10705665634669/625000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10372683435679/5000000000000:ℚ), (5276410637277/2500000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(20938213980191/10000000000000:ℚ), (4201519705947/2000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨81158699507089, 80000000000000, 3⟩ ⟨81723773591317, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-262231658377/10000000000000:ℚ), (167428568917/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(21715155881/1250000000000:ℚ), (91224597467/5000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(68090484737/10000000000000:ℚ), (71681949233/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(1863209323/500000000000:ℚ), (19914248639/5000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(6071128225097/10000000000000:ℚ), (608047455943/1000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(1753793537077/2000000000000:ℚ), (441663020123/500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10541442033371/10000000000000:ℚ), (219596604171/200000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(4621878227399/5000000000000:ℚ), (2424692485173/2500000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(4640510320629/5000000000000:ℚ), (973859843797/1000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2995093859333/10000000000000:ℚ), (192951538637/625000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(30062667246717/10000000000000:ℚ), (8128792364573/2500000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-1821047802917/10000000000000:ℚ), (-455261950729/2500000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨416757, 250000, -1⟩ ⟨416757, 250000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-210139791147/2000000000000:ℚ), (-524393661911/5000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(101/50:ℚ), (203/100:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1727401105567/2500000000000:ℚ), (216318706439/312500000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) (right:=powerIntervalFromScaled (416757/500000:ℚ) (6909604422268,6922198606048)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-1591808917939/5000000000000:ℚ), (-1583668858971/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(7879626010211/5000000000000:ℚ), (7884874724461/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-2020157956579/10000000000000:ℚ), (-15691324711/78125000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2383046508837/10000000000000:ℚ), (-2376387605351/10000000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨7879626010211, 5000000000000, -1⟩ ⟨7884874724461, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(89057412193/2500000000000:ℚ), (374556945829/10000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(83243/500000:ℚ), (83243/500000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(384634344669/2500000000000:ℚ), (1539276347821/10000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(27403631501/5000000000000:ℚ), (57654664763/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(28449902609/5000000000000:ℚ), (14392850981/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(28449902609/2500000000000:ℚ), (14392850981/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(4759938030549/10000000000000:ℚ), (633291543597/1250000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (416757/500000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14527254930719/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(902898477/976562500 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (30062667246717/10000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(633291543597/1250000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(416757/500000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14527254930719/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (902898477/976562500 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86937/100000 : ℝ)|=(13063/100000 : ℝ) by norm_num, show |(2:ℝ)-(86937/100000 : ℝ)|=(113063/100000 : ℝ) by norm_num, show (1:ℝ)/(151/50 : ℝ)=(50/151 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (633291543597/1250000000000 : ℝ)≤(30062667246717/10000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary151d50To303d100 (p : ℝ) (ha : (151/50 : ℝ)≤p) (hb : p≤(303/100 : ℝ)) :
    1<affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p ∧ affineFrameK (151/50 : ℝ) (22001/20000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (173761/250000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (151/50 : ℝ) (303/100 : ℝ),
      0<affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86937/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86937/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (151/50 : ℝ) (416757/500000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86937/100000 : ℝ) := by
    intro x hx
    exact localReplay428_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay428_anchorFacts.1 localReplay428_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(151/50 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(173761/250000 : ℝ))).trans localReplay428_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponents310SharedP303D100N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10234115639330, 10234115639333), (10470012347523, 10470012347526), (10707676379942, 10707676379945),
  (10947094302356, 10947094302359), (11188252979456, 11188252979459), (11431139563951, 11431139563954), (11675741486211, 11675741486214),
  (11922046444427, 11922046444430), (12170042395250, 12170042395253), (12419717544884, 12419717544887), (12671060340599, 12671060340602),
  (12924059462646, 12924059462649), (13178703816542, 13178703816545), (13434982525712, 13434982525715), (13692884924459, 13692884924462),
  (13952400551254, 13952400551257), (14213519142309, 14213519142312), (14476230625443, 14476230625446), (14740525114203, 14740525114206),
  (15006392902232, 15006392902235), (15273824457884, 15273824457887), (15542810419047, 15542810419050), (15813341588191, 15813341588194),
  (16085408927609, 16085408927612), (16359003554850, 16359003554853), (16634116738332, 16634116738335), (16910739893125, 16910739893128),
  (17188864576905, 17188864576908), (17468482486049, 17468482486052), (17749585451891, 17749585451894), (18032165437109, 18032165437112),
  (18316214532251, 18316214532254), (18601724952385, 18601724952388), (18888689033873, 18888689033876), (19177099231258, 19177099231261),
  (19466948114265, 19466948114268), (19758228364904, 19758228364907), (20050932774676, 20050932774679), (20345054241875, 20345054241878),
  (20640585768982, 20640585768985), (20937520460147, 20937520460150), (21235851518753, 21235851518756), (21535572245067, 21535572245070),
  (21836676033961, 21836676033964), (22139156372713, 22139156372716), (22443006838875, 22443006838878), (22748221098209, 22748221098212),
  (23054792902692, 23054792902695), (23362716088583, 23362716088586), (23671984574543, 23671984574546), (23982592359826, 23982592359829),
  (24294533522512, 24294533522515), (24607802217801, 24607802217804), (24922392676360, 24922392676363), (25238299202709, 25238299202712),
  (25555516173669, 25555516173672), (25874038036845, 25874038036848), (26193859309154, 26193859309157), (26514974575400, 26514974575403),
  (26837378486888, 26837378486891), (27161065760074, 27161065760077), (27486031175257, 27486031175260), (27812269575307, 27812269575310),
  (28139775864425, 28139775864428)
]

def supportGrid310SharedP303D100N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP303D100N64[i.val]!⟩

theorem supportGridValid310SharedP303D100N64 : supportGrid310SharedP303D100N64.Valid (303/203:ℚ) (303/203:ℚ) := by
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

private def localReplay430_supportWords : Array ℕ := #[910438608429785128916839172770432678950614912282935189390261159414846741444333696801424577988625095296023623975984779690437161042855492571894158757091103051910646163683436835745231933767418109735545656728259125837783352630353040653054607362176842560442779296917369422555766770558155684790165349916365670386656591211762593735464307626210652256345876054009053038103852733213140684816271600171896465949558306147580247,
  469458556913301840256526306787110500643231069928049127440650388696219270129972117285274157100730986244670464307891685046742020943255698163440416890357649695321863979961102669455954774182734206713184485563470158719013006452114140946755943849421307810859519376120827233760913182673471172612257033071076481605278584341371944944249194605687784545621798078338445503425766242966671253746517069922061688429526631539886015,
  154297788833430192375439921888239153854750668610517661298952481935215019421469793070720906939209729366377627860742939751963605633006360453183450768711150851818088206251262280088468231150046124419252587347515745336051687232392233666587236555906212708773805669531014429692451181597292408869743953735947728692258492202497084861750190533976843308653537781419708056784080444816124965163238576878631195247328424007776228]

private def localReplay430_model : ClippedChartReplay 64 48 7 0 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay430_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(485384702797/500000000000:ℚ),(171187963357/1250000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def localReplay430_tree : ClippedChartTree 48 7 0 :=
  .split 0 false
  (.split 1 false
  (.split 2 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3125581886257422379533751866104681516598733859255669127990624130044231887686586062520180186266743016361578014956891100430042674906028715608177078542960593450523602062472621166902523878289254715888605348410319213504808981094429440851511453884932226 (-179997131928708387/50000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3096769057282840795860191528593357434735536607721674130044990788420183643604775011901917971930371808512716310913418151632666851696674003275624989343685555372546629526351037944580213086856331199699668121938201232977470821208235513980732238085193858 (-891689246831255555223/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3105352458861565247862645688312363950613398797202898607363492567430772960346964815516904206471019562773445585394151687912377516610520151254300149060717068654291831025829328621994722949577925505287600942964093732700185103984463275377104381324083330 (-894160774551960761289/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3108713606980501112758546006322491103536182129142365036891563880306384900737758211572976459470390144480738864486579841758463290245669219385014978240739255214609608949818603819648028951134628312017888374522584478387154655070344679090362151011303554 (-447564293276142176679/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3023895838267916656215555148584997718290254992886897560126899811434185191078488454679800178195588837976663306153843904007709854314409626015635499566597398123298910064781700807736354457843668052500403451297335976908765194499374094328070885873885314 (-870705998111106880617/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3067675676810381703539455490992043786107393674883722615269880350840202068215600687328464539004653115947612574676146157142674911289473156388600799617062989476123949555569348142416765721714694752652853567903963701908712752861935290572875703922565248 (-441656018498367759603/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3099849862279350479295431025683158442503577782171241656126844605342420818879093987371863259517634549122700128509077406358548829131434540558339695082776784259532012094011631083649709331991548244019251497062812028810731294494884594691098147452784770 (-446288167224653067963/125000000000000000000:ℚ) true))

private theorem localReplay430_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay430_model.capPower j) (localReplay430_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay430_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤48) (j : Fin n) :
    Fin 48 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay430_supportThrough32 : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay430_model.core.support (localReplay430_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_supportThrough48 : ∀ j : Fin 16,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 16,((localReplay430_model.core.support (localReplay430_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay430_support_checked : ∀ j,((localReplay430_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay430_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay430_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h48 : j.val<48
  · let offset : Fin 16 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay430_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay430_supportThrough48 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay430_tree_checked : localReplay430_tree.check localReplay430_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed388Ordinary151d50To303d100ProjectionSupport16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay430_model.core.parameters p X localReplay430_model.core.orders localReplay430_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay430_model.core.signs i (localReplay430_model.core.orders i 0))
    (bank : ∀ j,(localReplay430_model.bank j).eval (chartPoint p X)≤(localReplay430_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay430_model.core.orders localReplay430_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay430_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay430_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay430_model,asRow,Row.eval]
    simp
  exact localReplay430_tree.sound ⟨hCore,localReplay430_cap_checked,bank⟩ ranges localReplay430_tree_checked

theorem exclude300Mixed388Ordinary151d50To303d100Projection {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (388:Fin 409)).1 (representativePattern (388:Fin 409)).2) : False := by
  rw [show representativePattern (388:Fin 409)=(localReplay430_model.core.orders,localReplay430_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay430_model.core.parameters.k:ℝ) (localReplay430_model.core.parameters.A:ℝ)
      (localReplay430_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay430_model.core.orders localReplay430_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay430_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay430_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay430_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay430_model.core.parameters.firstTail:ℝ)+(localReplay430_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay430_model.core.signs i (localReplay430_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed388Ordinary151d50To303d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay431_anchorFacts :
    (110347/100000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    scalarEnvelope (303/100 : ℝ) (829489/1000000 : ℝ)<cyclicRatio (303/100 : ℝ) (86651/100000 : ℝ) ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/(303/100 : ℝ))≤1 := by
  let v0 : ℝ := (303/100 : ℝ)
  have h0 : (⟨(303/100:ℚ), (303/100:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (303/100:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (86651/100000 : ℝ)
  have h8 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v10 : ℝ := (13349/100000 : ℝ)
  have h10 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v12 : ℝ := (113349/100000 : ℝ)
  have h12 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (829489/1000000 : ℝ)
  have h16 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(6478193926573/10000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6478193926573,6478193926576)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(11196432481/5000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (22392864962,22392864965)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(40840485028287/5000000000000:ℚ), (81680970056577/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,81680970056577)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(1418849139177/2500000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5675396556708,5675396556711)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(26478193926573/10000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(11196432481/2500000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(40862877893249/5000000000000:ℚ), (81725755786507/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(3918849139177/2500000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(3918849139177/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(13790090459787/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (26478193926573/10000000000000:ℚ) (13790090459787,13790090459790)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13790090459788,13790090459791)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(5000904620437/2500000000000:ℚ), (2500452310219/1250000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (40862877893249/5000000000000:ℚ) (20003618481748,20003618481751)) (right:=powerIntervalFromScaled (81725755786507/10000000000000:ℚ) (20003618481749,20003618481752)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(1845477361181/2000000000000:ℚ), (9227386805909/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3918849139177/5000000000000:ℚ) (9227386805905,9227386805908)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9227386805909)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(14505792068641/10000000000000:ℚ), (14505792068649/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(7185148774113/5000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14370297548226,14370297548229)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(8144294283969/5000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(2714764761323/5000000000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3937268967507/10000000000000:ℚ), (3937268967511/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(5494207931351/10000000000000:ℚ), (5494207931359/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(772613194091/10000000000000:ℚ), (154522638819/2000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(6062731032489/10000000000000:ℚ), (6062731032493/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5517384041733/5000000000000:ℚ), (11034768083491/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(772613194091/5000000000000:ℚ), (154522638819/1000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11034693770647/10000000000000:ℚ), (2206938754141/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5517384041733/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2206938754141/2000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(14370297548229/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(86651/100000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using ((by norm_num : (110347/100000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2206938754141/2000000000000 : ℝ)<(5517384041733/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay431_rateCell0 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (86651/100000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (86651/100000 : ℝ) := by
  have hpI : (⟨(303/100:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (86651/100000 : ℝ)
  have h6 : (⟨(86651/100000:ℚ), (86651/100000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (86651/100000:ℚ)
  let v8 : ℝ := (13349/100000 : ℝ)
  have h8 : (⟨(13349/100000:ℚ), (13349/100000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (13349/100000:ℚ)
  let v10 : ℝ := (113349/100000 : ℝ)
  have h10 : (⟨(113349/100000:ℚ), (113349/100000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (113349/100000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(25/76:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (829489/1000000 : ℝ)
  have h14 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (829489/1000000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (100/303 : ℝ)
  have h18 : (⟨(100/303:ℚ), (100/303:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (100/303:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (25/23028:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(829489/1000000:ℚ), (829489/1000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(3234459255671/5000000000000:ℚ), (404887120411/625000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) (right:=powerIntervalFromScaled (86651/100000:ℚ) (6468918511342,6478193926576)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(21946443357/10000000000000:ℚ), (4478572993/2000000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) (right:=powerIntervalFromScaled (13349/100000:ℚ) (21946443357,22392864965)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(40840485028287/5000000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (81680970056574,82249106132487)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(1132959314673/2000000000000:ℚ), (5675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (5664796573365,5675396556711)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(13234459255671/5000000000000:ℚ), (1654887120411/625000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(21946443357/5000000000000:ℚ), (4478572993/1000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(10215607867911/1250000000000:ℚ), (82293891862417/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(3132959314673/2000000000000:ℚ), (15675396556711/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(3916199143341/5000000000000:ℚ), (1959424569589/2500000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(13773932789901/10000000000000:ℚ), (13790090459791/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (13234459255671/5000000000000:ℚ) (13773932789901,13788495974715)) (right:=powerIntervalFromScaled (1654887120411/625000000000:ℚ) (13775520351128,13790090459791)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(4989494200143/2500000000000:ℚ), (5012351595609/2500000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (10215607867911/1250000000000:ℚ) (19957976800572,20003546357091)) (right:=powerIntervalFromScaled (82293891862417/10000000000000:ℚ) (20003581669872,20049406382436)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9225327024433/10000000000000:ℚ), (9229827809083/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3916199143341/5000000000000:ℚ) (9225327024433,9227774259353)) (right:=powerIntervalFromScaled (1959424569589/2500000000000:ℚ) (9227386805906,9229827809083)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(7236347309963/5000000000000:ℚ), (7278025342601/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14353168428809/10000000000000:ℚ), (14370297548229/10000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14370297548229)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(1626917288237/1000000000000:ℚ), (16288588567943/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(84735275429/156250000000:ℚ), (678691190331/1250000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(786515163663/2000000000000:ℚ), (788377525209/2000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(2721974657399/5000000000000:ℚ), (2763652690037/5000000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(770172190917/10000000000000:ℚ), (774672975567/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-716408146061/5000000000000:ℚ), (-1432816292121/10000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨86651, 50000, -1⟩ ⟨86651, 50000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-928206180153/10000000000000:ℚ), (-185375436709/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-1410873393833/5000000000000:ℚ), (-2808437866141/10000000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-21321209527/200000000000:ℚ), (-106066066059/1000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(9733860652641/10000000000000:ℚ), (973736430559/1000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨13234459255671, 10000000000000, 1⟩ ⟨1654887120411, 1250000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-540171239097/500000000000:ℚ), (-10794521313231/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-4027457420629/2000000000000:ℚ), (-2517160887893/1250000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨13349, 12500, -3⟩ ⟨13349, 12500, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-45093155087/10000000000000:ℚ), (-44194183077/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-45093155087/5000000000000:ℚ), (-44194183077/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(56616934100111/10000000000000:ℚ), (28505368009657/5000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56526747789937/10000000000000:ℚ), (1423058691329/250000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(171276045803509/10000000000000:ℚ), (173043936865607/10000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(20812728858401/10000000000000:ℚ), (2117396476831/1000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2625966478209/1250000000000:ℚ), (21077117939811/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨10215607867911, 10000000000000, 3⟩ ⟨82293891862417, 80000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-26438908141/1000000000000:ℚ), (83116471319/5000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(182698104741/10000000000000:ℚ), (191601573451/10000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(574779319/80000000000:ℚ), (4720449197/625000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(39113368497/10000000000000:ℚ), (41746182789/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1211622474791/2000000000000:ℚ), (1213484836337/2000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547982564759/625000000000:ℚ), (8831773391723/10000000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(10530132231821/10000000000000:ℚ), (5484828862289/5000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9232526188231/10000000000000:ℚ), (1211019140103/1250000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(1158954944591/1250000000000:ℚ), (9729899303613/10000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(23153581361/78125000000:ℚ), (152755523823/500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(15173984096757/5000000000000:ℚ), (32830704297659/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-934727152201/5000000000000:ℚ), (-1869454304401/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨829489, 500000, -1⟩ ⟨829489, 500000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-530494726107/5000000000000:ℚ), (-1059007833763/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(203/100:ℚ), (51/25:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(6829260633191/10000000000000:ℚ), (3421019782487/5000000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) (right:=powerIntervalFromScaled (829489/1000000:ℚ) (6829260633191,6842039564974)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-3225407934731/10000000000000:ℚ), (-3208793736301/10000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(3916199143341/2500000000000:ℚ), (1959424569589/1250000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-1029508401091/5000000000000:ℚ), (-20470255567/100000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-1221581676473/5000000000000:ℚ), (-609099721703/2500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨3916199143341, 2500000000000, -1⟩ ⟨1959424569589, 1250000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(37738208463/1000000000000:ℚ), (198068898123/5000000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(170511/1000000:ℚ), (170511/1000000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(1573019736263/10000000000000:ℚ), (314757433911/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(59362946723/10000000000000:ℚ), (62343658111/10000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(29658260183/5000000000000:ℚ), (15002955477/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(29658260183/2500000000000:ℚ), (15002955477/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(989187543981/2000000000000:ℚ), (5255168183023/10000000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (829489/1000000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(7278025342601/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(9229827809083/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (15173984096757/5000000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(5255168183023/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(829489/1000000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (7278025342601/5000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (9229827809083/10000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(86651/100000 : ℝ)|=(13349/100000 : ℝ) by norm_num, show |(2:ℝ)-(86651/100000 : ℝ)|=(113349/100000 : ℝ) by norm_num, show (1:ℝ)/(303/100 : ℝ)=(100/303 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (5255168183023/10000000000000 : ℝ)≤(15173984096757/5000000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary303d100To76d25 (p : ℝ) (ha : (303/100 : ℝ)≤p) (hb : p≤(76/25 : ℝ)) :
    1<affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p ∧ affineFrameK (303/100 : ℝ) (110347/100000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (695879/1000000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (303/100 : ℝ) (76/25 : ℝ),
      0<affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (86651/100000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (86651/100000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (303/100 : ℝ) (829489/1000000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (86651/100000 : ℝ) := by
    intro x hx
    exact localReplay431_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay431_anchorFacts.1 localReplay431_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(303/100 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(695879/1000000 : ℝ))).trans localReplay431_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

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

private def localReplay433_supportWords : Array ℕ := #[368215167291216574389846441728584692709793398441636078266185929171498370292887451252779300998853584754970713146974085329576009456608581922156883598684805310766989444304918517550591139953254451182956654446179165181623565252614565659846812655440632568533346930721608819009642489057945282393724754348636858714970340259429601658837300619293783454304704528611388194427211510878139617192721653979300342043360790000413893,
  817469881119104203845401858303027100383181441176639422895653535189727477163987186899746909470218262758171403460385593493791815554724096372543276855548280721249840391495828783367187674630622784636345791288635006295897873028340850421480410592365020435262489696137673105528513968142724299629469217388207223754204429610249153324328811777513602812747140652737295608653601828194567309080989383305233227413652098893470543,
  575493884577132089950387659433481438521062279207275811533800861993045232595664105037548029221041826084481841780050447584685170822492562754941267738995828571223301811444467537875592044755661619127864680318374759503803487146747992076413032826732491700412696545354133395736119413714314440780525541185327764529749954752839689727500035373334639586847967655739642891409635395211277126443425385999503828832522691432455203]

private def localReplay433_model : ClippedChartReplay 64 48 7 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay433_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4854958073023/5000000000000:ℚ),(169652269819/1250000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay433_tree : ClippedChartTree 48 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 0 false
  (.split 0 false
  (.split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3143472090840044597460925488638224831304602649791875571999697317053718147509805421781297382987731802708785898736965438722097425737760421233782596172694547919360841802106543526307395526376496183755060702339902549256218339571581656594289468900352130 (-9051370316037778611/2500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3109151013099139239663388354804401337040560446602742644755423408654034601437219432594757898062426541425965353385509930573363554708436829481649095001251684132656581667198361321231417429059365838334062280289673864030892101663156353641923897781416066 (-11190681685043114157/3125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3116320847711956235858839497337703381470298615790448936334867304168198096506939842806329613148973344729781380872433485242559220844911478474308183012143316110208376540705480862254107990739933398726207161878394861579310808779494377666413148461277314 (-22432975883118235839/6250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3118610216698532418047653713261147771289961456110078080565103543475477398230584200995456910777267969487886242837241310571567388115332039121954043020539451168379052862013987801409459709115522056065353906727590848708956663117542892384913032423862400 (-448989109280584803/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3048881878131310001776013064129149770052155294478663143317177183125485571559055259360311302263805384792731475341361984190082674288030147910920560299671349786357273388839785815147817393226738741921007674936268894298785155120333575847089198919287044 (-219475135260741748077/62500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109369364524884874340092053411679592004702833297229029295617459025341563936496832309139316633063845000877381157786006293460962520528139047676826079392443913973593818954791938956449054608677562532089273482914620383769169263765902934481982077239558 (-895317385628116215417/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3126949636671035199902889292980101650300821746652290983842854235992404252219787432021216492647595574743807552489213039830870895188133296726982471379104971602280357902985469458509393909033966507523666352699988646941121804430804480083276468943388802 (-225094870804177321689/62500000000000000000:ℚ) true))

private theorem localReplay433_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay433_model.capPower j) (localReplay433_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def localReplay433_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤48) (j : Fin n) :
    Fin 48 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay433_supportThrough32 : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay433_model.core.support (localReplay433_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_supportThrough48 : ∀ j : Fin 16,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 16,((localReplay433_model.core.support (localReplay433_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay433_support_checked : ∀ j,((localReplay433_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay433_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay433_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h48 : j.val<48
  · let offset : Fin 16 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay433_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay433_supportThrough48 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay433_tree_checked : localReplay433_tree.check localReplay433_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed388Ordinary303d100To76d25ProjectionSupport16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay433_model.core.parameters p X localReplay433_model.core.orders localReplay433_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay433_model.core.signs i (localReplay433_model.core.orders i 0))
    (bank : ∀ j,(localReplay433_model.bank j).eval (chartPoint p X)≤(localReplay433_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay433_model.core.orders localReplay433_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay433_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay433_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay433_model,asRow,Row.eval]
    simp
  exact localReplay433_tree.sound ⟨hCore,localReplay433_cap_checked,bank⟩ ranges localReplay433_tree_checked

theorem exclude300Mixed388Ordinary303d100To76d25Projection {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (388:Fin 409)).1 (representativePattern (388:Fin 409)).2) : False := by
  rw [show representativePattern (388:Fin 409)=(localReplay433_model.core.orders,localReplay433_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay433_model.core.parameters.k:ℝ) (localReplay433_model.core.parameters.A:ℝ)
      (localReplay433_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay433_model.core.orders localReplay433_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay433_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay433_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay433_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay433_model.core.parameters.firstTail:ℝ)+(localReplay433_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay433_model.core.signs i (localReplay433_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed388Ordinary303d100To76d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold Set

namespace HlawkaSchatten.MiddlePrimal

set_option maxHeartbeats 14000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem localReplay434_anchorFacts :
    (11069/10000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    scalarEnvelope (76/25 : ℝ) (103191/125000 : ℝ)<cyclicRatio (76/25 : ℝ) (21593/25000 : ℝ) ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/(76/25 : ℝ))≤1 := by
  let v0 : ℝ := (76/25 : ℝ)
  have h0 : (⟨(76/25:ℚ), (76/25:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (76/25:ℚ)
  let v2 : ℝ := (1 : ℝ)
  have h2 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v4 : ℝ := (2 : ℝ)
  have h4 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v6 : ℝ := (3 : ℝ)
  have h6 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v8 : ℝ := (21593/25000 : ℝ)
  have h8 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v10 : ℝ := (3407/25000 : ℝ)
  have h10 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v12 : ℝ := (28407/25000 : ℝ)
  have h12 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v12 := by simpa [v12,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v14 : ℝ := 1/v0
  have h14 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v14 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal h0 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v16 : ℝ := (103191/125000 : ℝ)
  have h16 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v18 : ℝ := v8 ^ v0
  have h18 : (⟨(1601451741141/2500000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v18 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6405806964564,6405806964567)) h8 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v20 : ℝ := v10 ^ v0
  have h20 : (⟨(23370804347/10000000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (23370804347,23370804350)) h10 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v4 ^ v0
  have h22 : (⟨(20562276533121/2500000000000:ℚ), (82249106132487/10000000000000:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82249106132487)) h4 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v16 ^ v0
  have h24 : (⟨(2791481159367/5000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5582962318734,5582962318737)) h16 h0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v18 + v4
  have h26 : (⟨(6601451741141/2500000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_add h18 h4) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v4 * v20
  have h28 : (⟨(23370804347/5000000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h20) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v28 + v22
  have h30 : (⟨(41147923870589/5000000000000:ℚ), (82295847741187/10000000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_add h28 h22) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v2 + v24
  have h32 : (⟨(7791481159367/5000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_add h2 h24) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v32 / v4
  have h34 : (⟨(7791481159367/10000000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h32 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v26 ^ v14
  have h36 : (⟨(2752624164293/2000000000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (6601451741141/2500000000000:ℚ) (13763120821465,13763120821468)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13763120821466,13763120821469)) h26 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v30 ^ v14
  have h38 : (⟨(2500467257307/1250000000000:ℚ), (20003738058459/10000000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147923870589/5000000000000:ℚ) (20003738058456,20003738058459)) (right:=powerIntervalFromScaled (82295847741187/10000000000000:ℚ) (20003738058456,20003738058459)) h30 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v34 ^ v14
  have h40 : (⟨(4605944459177/5000000000000:ℚ), (4605944459179/5000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (7791481159367/10000000000000:ℚ) (9211888918354,9211888918357)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9211888918358)) h34 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v38 / v36
  have h42 : (⟨(7267151948289/5000000000000:ℚ), (7267151948293/5000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h38 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v6 ^ v14
  have h44 : (⟨(14353168428809/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14353168428809,14353168428812)) h6 h14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v44 * v12
  have h46 : (⟨(16309218222287/10000000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h44 h12) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v46 / v6
  have h48 : (⟨(1087281214819/2000000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h6 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v48 / v36
  have h50 : (⟨(3949980636379/10000000000000:ℚ), (1974990318191/5000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h48 h36 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 - v42
  have h52 : (⟨(2732848051707/5000000000000:ℚ), (2732848051711/5000000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h4 h42) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v2 - v40
  have h54 : (⟨(394055540821/5000000000000:ℚ), (394055540823/5000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h40) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v2 - v50
  have h56 : (⟨(3025009681809/5000000000000:ℚ), (6050019363621/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v52
  have h58 : (⟨(5534536909059/5000000000000:ℚ), (11069073818141/10000000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h52 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v16
  have h60 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h16) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v4 * v54
  have h62 : (⟨(394055540821/2500000000000:ℚ), (394055540823/2500000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h4 h54) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := v60 / v62
  have h64 : (⟨(11068998017107/10000000000000:ℚ), (2767249504291/2500000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h60 h62 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h58Lo : (5534536909059/5000000000000 : ℝ)≤v58 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h58.1
  have h64Hi : v64≤(2767249504291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h64.2
  have h44Hi : v44≤(3588292107203/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h44.2
  rw [cyclicRatio_eq_normalized (by norm_num : (0:ℝ)<(21593/25000 : ℝ))]
  refine ⟨?_,?_,?_⟩
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using ((by norm_num : (11069/10000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo)
  · simpa only [normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, scalarEnvelope, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num] using (h64Hi.trans_lt ((by norm_num : (2767249504291/2500000000000 : ℝ)<(5534536909059/5000000000000 : ℝ)).trans_le h58Lo))
  · have H := mul_le_mul_of_nonneg_left h44Hi (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))
    exact H.trans (by norm_num)
private theorem localReplay434_rateCell0 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ normalizedCyclicB p (21593/25000 : ℝ)<2 ∧ scalarEnvelopeRoot p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<1 ∧
    (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) ∧
    scaledEnvelopeExponentRate p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p) (0 : ℝ)≤scaledCyclicExponentRate p (21593/25000 : ℝ) := by
  have hpI : (⟨(76/25:ℚ), (61/20:ℚ)⟩ : RatInterval).Contains p := by simpa [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using And.intro ha hb
  let v0 : ℝ := (1 : ℝ)
  have h0 : (⟨(1:ℚ), (1:ℚ)⟩ : RatInterval).Contains v0 := by simpa [v0,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (1:ℚ)
  let v2 : ℝ := (2 : ℝ)
  have h2 : (⟨(2:ℚ), (2:ℚ)⟩ : RatInterval).Contains v2 := by simpa [v2,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (2:ℚ)
  let v4 : ℝ := (3 : ℝ)
  have h4 : (⟨(3:ℚ), (3:ℚ)⟩ : RatInterval).Contains v4 := by simpa [v4,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3:ℚ)
  let v6 : ℝ := (21593/25000 : ℝ)
  have h6 : (⟨(21593/25000:ℚ), (21593/25000:ℚ)⟩ : RatInterval).Contains v6 := by simpa [v6,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (21593/25000:ℚ)
  let v8 : ℝ := (3407/25000 : ℝ)
  have h8 : (⟨(3407/25000:ℚ), (3407/25000:ℚ)⟩ : RatInterval).Contains v8 := by simpa [v8,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (3407/25000:ℚ)
  let v10 : ℝ := (28407/25000 : ℝ)
  have h10 : (⟨(28407/25000:ℚ), (28407/25000:ℚ)⟩ : RatInterval).Contains v10 := by simpa [v10,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (28407/25000:ℚ)
  let v12 : ℝ := 1/p
  have h12 : (⟨(20/61:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v12 := RatInterval.contains_of_endpoints (RatInterval.contains_reciprocal hpI (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v14 : ℝ := (103191/125000 : ℝ)
  have h14 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v14 := by simpa [v14,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (103191/125000:ℚ)
  let v16 : ℝ := (0 : ℝ)
  have h16 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v16 := by simpa [v16,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (0:ℚ)
  let v18 : ℝ := (25/76 : ℝ)
  have h18 : (⟨(25/76:ℚ), (25/76:ℚ)⟩ : RatInterval).Contains v18 := by simpa [v18,RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat,RatInterval.point] using RatInterval.point_contains (25/76:ℚ)
  let v20 : ℝ := v18 - v12
  have h20 : (⟨(0:ℚ), (5/4636:ℚ)⟩ : RatInterval).Contains v20 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h18 h12) (by decide +kernel) (by decide +kernel)
  let v22 : ℝ := v16 * v20
  have h22 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v22 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h20) (by decide +kernel) (by decide +kernel)
  let v24 : ℝ := v14 - v22
  have h24 : (⟨(103191/125000:ℚ), (103191/125000:ℚ)⟩ : RatInterval).Contains v24 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h14 h22) (by decide +kernel) (by decide +kernel)
  let v26 : ℝ := v6 ^ p
  have h26 : (⟨(159910722591/250000000000:ℚ), (6405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v26 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) (right:=powerIntervalFromScaled (21593/25000:ℚ) (6396428903640,6405806964567)) h6 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v28 : ℝ := v8 ^ p
  have h28 : (⟨(916385001/400000000000:ℚ), (467416087/200000000000:ℚ)⟩ : RatInterval).Contains v28 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) (right:=powerIntervalFromScaled (3407/25000:ℚ) (22909625025,23370804350)) h8 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v30 : ℝ := v2 ^ p
  have h30 : (⟨(20562276533121/2500000000000:ℚ), (5176324619207/625000000000:ℚ)⟩ : RatInterval).Contains v30 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) (right:=powerIntervalFromScaled (2:ℚ) (82249106132484,82821193907312)) h2 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v32 : ℝ := v24 ^ p
  have h32 : (⟨(5572268243249/10000000000000:ℚ), (5582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v32 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (5572268243249,5582962318737)) h24 hpI (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v34 : ℝ := v26 + v2
  have h34 : (⟨(659910722591/250000000000:ℚ), (26405806964567/10000000000000:ℚ)⟩ : RatInterval).Contains v34 := RatInterval.contains_of_endpoints (RatInterval.contains_add h26 h2) (by decide +kernel) (by decide +kernel)
  let v36 : ℝ := v2 * v28
  have h36 : (⟨(916385001/200000000000:ℚ), (467416087/100000000000:ℚ)⟩ : RatInterval).Contains v36 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h28) (by decide +kernel) (by decide +kernel)
  let v38 : ℝ := v36 + v30
  have h38 : (⟨(41147462691267/5000000000000:ℚ), (20716983879003/2500000000000:ℚ)⟩ : RatInterval).Contains v38 := RatInterval.contains_of_endpoints (RatInterval.contains_add h36 h30) (by decide +kernel) (by decide +kernel)
  let v40 : ℝ := v0 + v32
  have h40 : (⟨(15572268243249/10000000000000:ℚ), (15582962318737/10000000000000:ℚ)⟩ : RatInterval).Contains v40 := RatInterval.contains_of_endpoints (RatInterval.contains_add h0 h32) (by decide +kernel) (by decide +kernel)
  let v42 : ℝ := v40 / v2
  have h42 : (⟨(973266765203/1250000000000:ℚ), (7791481159369/10000000000000:ℚ)⟩ : RatInterval).Contains v42 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h40 h2 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v44 : ℝ := v34 ^ v12
  have h44 : (⟨(4399076471/3200000000:ℚ), (13763120821469/10000000000000:ℚ)⟩ : RatInterval).Contains v44 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (659910722591/250000000000:ℚ) (13747113971875,13761512737570)) (right:=powerIntervalFromScaled (26405806964567/10000000000000:ℚ) (13748715106028,13763120821469)) h34 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v46 : ℝ := v38 ^ v12
  have h46 : (⟨(19958243337053/10000000000000:ℚ), (50123436331/25000000000:ℚ)⟩ : RatInterval).Contains v46 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (41147462691267/5000000000000:ℚ) (19958243337053,20003664308614)) (right:=powerIntervalFromScaled (20716983879003/2500000000000:ℚ) (20003700070274,20049374532400)) h38 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v48 : ℝ := v42 ^ v12
  have h48 : (⟨(9209808894281/10000000000000:ℚ), (4607184307207/5000000000000:ℚ)⟩ : RatInterval).Contains v48 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (973266765203/1250000000000:ℚ) (9209808894281,9212294851250)) (right:=powerIntervalFromScaled (7791481159369/10000000000000:ℚ) (9211888918355,9214368614414)) h42 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v50 : ℝ := v46 / v44
  have h50 : (⟨(580049934777/400000000000:ℚ), (14584424464233/10000000000000:ℚ)⟩ : RatInterval).Contains v50 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h46 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v52 : ℝ := v4 ^ v12
  have h52 : (⟨(14336171848731/10000000000000:ℚ), (3588292107203/2500000000000:ℚ)⟩ : RatInterval).Contains v52 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) (right:=powerIntervalFromScaled (3:ℚ) (14336171848731,14353168428812)) h4 h12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v54 : ℝ := v52 * v10
  have h54 : (⟨(4072476337069/2500000000000:ℚ), (16309218222291/10000000000000:ℚ)⟩ : RatInterval).Contains v54 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h52 h10) (by decide +kernel) (by decide +kernel)
  let v56 : ℝ := v54 / v4
  have h56 : (⟨(217198737977/400000000000:ℚ), (5436406074097/10000000000000:ℚ)⟩ : RatInterval).Contains v56 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h54 h4 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v58 : ℝ := v56 / v44
  have h58 : (⟨(3945303190941/10000000000000:ℚ), (988644977633/2500000000000:ℚ)⟩ : RatInterval).Contains v58 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h56 h44 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v60 : ℝ := v2 - v50
  have h60 : (⟨(5415575535767/10000000000000:ℚ), (219950065223/400000000000:ℚ)⟩ : RatInterval).Contains v60 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h2 h50) (by decide +kernel) (by decide +kernel)
  let v62 : ℝ := v0 - v48
  have h62 : (⟨(392815692793/5000000000000:ℚ), (790191105719/10000000000000:ℚ)⟩ : RatInterval).Contains v62 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h48) (by decide +kernel) (by decide +kernel)
  let v64 : ℝ := Real.log v6
  have h64 : (⟨(-366266591939/2500000000000:ℚ), (-293013273551/2000000000000:ℚ)⟩ : RatInterval).Contains v64 := RatInterval.contains_log_of_witnesses h6 ⟨21593, 12500, -1⟩ ⟨21593, 12500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v66 : ℝ := v26 * v64
  have h66 : (⟨(-938493234213/10000000000000:ℚ), (-187423857209/2000000000000:ℚ)⟩ : RatInterval).Contains v66 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h26 h64) (by decide +kernel) (by decide +kernel)
  let v68 : ℝ := p * v66
  have h68 : (⟨(-57248087287/200000000000:ℚ), (-356105328697/1250000000000:ℚ)⟩ : RatInterval).Contains v68 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h66) (by decide +kernel) (by decide +kernel)
  let v70 : ℝ := v68 / v34
  have h70 : (⟨(-216878152329/2000000000000:ℚ), (-1078869747627/10000000000000:ℚ)⟩ : RatInterval).Contains v70 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h68 h34 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v72 : ℝ := Real.log v34
  have h72 : (⟨(970643639207/1000000000000:ℚ), (1941997707499/2000000000000:ℚ)⟩ : RatInterval).Contains v72 := RatInterval.contains_log_of_witnesses h34 ⟨659910722591, 500000000000, 1⟩ ⟨26405806964567, 20000000000000, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v74 : ℝ := v70 - v72
  have h74 : (⟨(-539718964957/500000000000:ℚ), (-10785306139697/10000000000000:ℚ)⟩ : RatInterval).Contains v74 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h70 h72) (by decide +kernel) (by decide +kernel)
  let v76 : ℝ := Real.log v8
  have h76 : (⟨(-9965218430947/5000000000000:ℚ), (-19930436861893/10000000000000:ℚ)⟩ : RatInterval).Contains v76 := RatInterval.contains_log_of_witnesses h8 ⟨3407, 3125, -3⟩ ⟨3407, 3125, -3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v78 : ℝ := v28 * v76
  have h78 : (⟨(-46579034051/10000000000000:ℚ), (-45659883509/10000000000000:ℚ)⟩ : RatInterval).Contains v78 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h28 h76) (by decide +kernel) (by decide +kernel)
  let v80 : ℝ := v2 * v78
  have h80 : (⟨(-46579034051/5000000000000:ℚ), (-45659883509/5000000000000:ℚ)⟩ : RatInterval).Contains v80 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h78) (by decide +kernel) (by decide +kernel)
  let v82 : ℝ := Real.log v2
  have h82 : (⟨(6931471805599/10000000000000:ℚ), (8664339757/12500000000:ℚ)⟩ : RatInterval).Contains v82 := RatInterval.contains_log_of_witnesses h2 ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v84 : ℝ := v30 * v82
  have h84 : (⟨(57010736019303/10000000000000:ℚ), (57407277047467/10000000000000:ℚ)⟩ : RatInterval).Contains v84 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h30 h82) (by decide +kernel) (by decide +kernel)
  let v86 : ℝ := v80 + v84
  have h86 : (⟨(56917577951201/10000000000000:ℚ), (57315957280449/10000000000000:ℚ)⟩ : RatInterval).Contains v86 := RatInterval.contains_of_endpoints (RatInterval.contains_add h80 h84) (by decide +kernel) (by decide +kernel)
  let v88 : ℝ := p * v86
  have h88 : (⟨(173029436971651/10000000000000:ℚ), (17481366970537/1000000000000:ℚ)⟩ : RatInterval).Contains v88 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h86) (by decide +kernel) (by decide +kernel)
  let v90 : ℝ := v88 / v38
  have h90 : (⟨(10440071657041/5000000000000:ℚ), (4248467785657/2000000000000:ℚ)⟩ : RatInterval).Contains v90 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h88 h38 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v92 : ℝ := Real.log v38
  have h92 : (⟨(2634655440993/1250000000000:ℚ), (21146631092363/10000000000000:ℚ)⟩ : RatInterval).Contains v92 := RatInterval.contains_log_of_witnesses h38 ⟨41147462691267, 40000000000000, 3⟩ ⟨20716983879003, 20000000000000, 3⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v94 : ℝ := v90 - v92
  have h94 : (⟨(-266487778281/10000000000000:ℚ), (165095400341/10000000000000:ℚ)⟩ : RatInterval).Contains v94 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h90 h92) (by decide +kernel) (by decide +kernel)
  let v96 : ℝ := Real.log v4
  have h96 : (⟨(10986122886681/10000000000000:ℚ), (5493061443341/5000000000000:ℚ)⟩ : RatInterval).Contains v96 := RatInterval.contains_log_of_witnesses h4 ⟨3, 2, 1⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v98 : ℝ := v96 + v74
  have h98 : (⟨(191743587541/10000000000000:ℚ), (40163349397/2000000000000:ℚ)⟩ : RatInterval).Contains v98 := RatInterval.contains_of_endpoints (RatInterval.contains_add h96 h74) (by decide +kernel) (by decide +kernel)
  let v100 : ℝ := v58 * v98
  have h100 : (⟨(9456082347/1250000000000:ℚ), (79414587333/10000000000000:ℚ)⟩ : RatInterval).Contains v100 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h58 h98) (by decide +kernel) (by decide +kernel)
  let v102 : ℝ := v100 * v60
  have h102 : (⟨(20484051289/5000000000000:ℚ), (43668109159/10000000000000:ℚ)⟩ : RatInterval).Contains v102 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h100 h60) (by decide +kernel) (by decide +kernel)
  let v104 : ℝ := v0 - v58
  have h104 : (⟨(1511355022367/2500000000000:ℚ), (6054696809059/10000000000000:ℚ)⟩ : RatInterval).Contains v104 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h58) (by decide +kernel) (by decide +kernel)
  let v106 : ℝ := v104 * v50
  have h106 : (⟨(547913363843/625000000000:ℚ), (2207606706639/2500000000000:ℚ)⟩ : RatInterval).Contains v106 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h104 h50) (by decide +kernel) (by decide +kernel)
  let v108 : ℝ := v94 - v74
  have h108 : (⟨(1314852295177/1250000000000:ℚ), (10959474699481/10000000000000:ℚ)⟩ : RatInterval).Contains v108 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h94 h74) (by decide +kernel) (by decide +kernel)
  let v110 : ℝ := v106 * v108
  have h110 : (⟨(9221441843291/10000000000000:ℚ), (4838841969563/5000000000000:ℚ)⟩ : RatInterval).Contains v110 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h106 h108) (by decide +kernel) (by decide +kernel)
  let v112 : ℝ := v102 + v110
  have h112 : (⟨(9262409945869/10000000000000:ℚ), (1944270409657/2000000000000:ℚ)⟩ : RatInterval).Contains v112 := RatInterval.contains_of_endpoints (RatInterval.contains_add h102 h110) (by decide +kernel) (by decide +kernel)
  let v114 : ℝ := v60 * v60
  have h114 : (⟨(2932845838359/10000000000000:ℚ), (755906737369/2500000000000:ℚ)⟩ : RatInterval).Contains v114 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h60 h60) (by decide +kernel) (by decide +kernel)
  let v116 : ℝ := v112 / v114
  have h116 : (⟨(7658360390221/2500000000000:ℚ), (33146481554327/10000000000000:ℚ)⟩ : RatInterval).Contains v116 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h112 h114 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v118 : ℝ := Real.log v24
  have h118 : (⟨(-958660486801/5000000000000:ℚ), (-1917320973601/10000000000000:ℚ)⟩ : RatInterval).Contains v118 := RatInterval.contains_log_of_witnesses h24 ⟨103191, 62500, -1⟩ ⟨103191, 62500, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v120 : ℝ := v32 * v118
  have h120 : (⟨(-214086614971/2000000000000:ℚ), (-1068382677331/10000000000000:ℚ)⟩ : RatInterval).Contains v120 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h32 h118) (by decide +kernel) (by decide +kernel)
  let v122 : ℝ := p * v120
  have h122 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v122 := RatInterval.contains_of_endpoints (RatInterval.contains_mul hpI h120) (by decide +kernel) (by decide +kernel)
  let v124 : ℝ := p - v0
  have h124 : (⟨(51/25:ℚ), (41/20:ℚ)⟩ : RatInterval).Contains v124 := RatInterval.contains_of_endpoints (RatInterval.contains_sub hpI h0) (by decide +kernel) (by decide +kernel)
  let v126 : ℝ := v24 ^ v124
  have h126 : (⟨(1349988914549/2000000000000:ℚ), (845362349723/1250000000000:ℚ)⟩ : RatInterval).Contains v126 := RatInterval.contains_of_endpoints (RatInterval.contains_rpow_of_certificates (left:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) (right:=powerIntervalFromScaled (103191/125000:ℚ) (6749944572745,6762898797784)) h24 h124 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v128 : ℝ := v16 * v126
  have h128 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v128 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h126) (by decide +kernel) (by decide +kernel)
  let v130 : ℝ := v122 - v128
  have h130 : (⟨(-816205219577/2500000000000:ℚ), (-1623941669543/5000000000000:ℚ)⟩ : RatInterval).Contains v130 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h122 h128) (by decide +kernel) (by decide +kernel)
  let v132 : ℝ := v2 * v42
  have h132 : (⟨(973266765203/625000000000:ℚ), (7791481159369/5000000000000:ℚ)⟩ : RatInterval).Contains v132 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h42) (by decide +kernel) (by decide +kernel)
  let v134 : ℝ := v130 / v132
  have h134 : (⟨(-524140225963/2500000000000:ℚ), (-2084252835021/10000000000000:ℚ)⟩ : RatInterval).Contains v134 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h130 h132 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  let v136 : ℝ := Real.log v42
  have h136 : (⟨(-2502406179557/10000000000000:ℚ), (-124777057597/500000000000:ℚ)⟩ : RatInterval).Contains v136 := RatInterval.contains_log_of_witnesses h42 ⟨973266765203, 625000000000, -1⟩ ⟨7791481159369, 5000000000000, -1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  let v138 : ℝ := v134 - v136
  have h138 : (⟨(49872531011/1250000000000:ℚ), (52269168067/1250000000000:ℚ)⟩ : RatInterval).Contains v138 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h134 h136) (by decide +kernel) (by decide +kernel)
  let v140 : ℝ := v16 * v62
  have h140 : (⟨(0:ℚ), (0:ℚ)⟩ : RatInterval).Contains v140 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h16 h62) (by decide +kernel) (by decide +kernel)
  let v142 : ℝ := v0 - v24
  have h142 : (⟨(21809/125000:ℚ), (21809/125000:ℚ)⟩ : RatInterval).Contains v142 := RatInterval.contains_of_endpoints (RatInterval.contains_sub h0 h24) (by decide +kernel) (by decide +kernel)
  let v144 : ℝ := v142 * v48
  have h144 : (⟨(803426888701/5000000000000:ℚ), (321529864179/2000000000000:ℚ)⟩ : RatInterval).Contains v144 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h142 h48) (by decide +kernel) (by decide +kernel)
  let v146 : ℝ := v144 * v138
  have h146 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v146 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h144 h138) (by decide +kernel) (by decide +kernel)
  let v148 : ℝ := v140 + v146
  have h148 : (⟨(32055145937/5000000000000:ℚ), (33612197019/5000000000000:ℚ)⟩ : RatInterval).Contains v148 := RatInterval.contains_of_endpoints (RatInterval.contains_add h140 h146) (by decide +kernel) (by decide +kernel)
  let v150 : ℝ := v62 * v62
  have h150 : (⟨(61721667401/10000000000000:ℚ), (15610049589/2500000000000:ℚ)⟩ : RatInterval).Contains v150 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h62 h62) (by decide +kernel) (by decide +kernel)
  let v152 : ℝ := v2 * v150
  have h152 : (⟨(61721667401/5000000000000:ℚ), (15610049589/1250000000000:ℚ)⟩ : RatInterval).Contains v152 := RatInterval.contains_of_endpoints (RatInterval.contains_mul h2 h150) (by decide +kernel) (by decide +kernel)
  let v154 : ℝ := v148 / v152
  have h154 : (⟨(5133735443029/10000000000000:ℚ), (1361442360291/2500000000000:ℚ)⟩ : RatInterval).Contains v154 := RatInterval.contains_of_endpoints (RatInterval.contains_divPos h148 h152 (by decide +kernel)) (by decide +kernel) (by decide +kernel)
  have h24Lo : (103191/125000 : ℝ)≤v24 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h24.1
  have h50Hi : v50≤(14584424464233/10000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h50.2
  have h48Hi : v48≤(4607184307207/5000000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h48.2
  have h116Lo : (7658360390221/2500000000000 : ℝ)≤v116 := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h116.1
  have h154Hi : v154≤(1361442360291/2500000000000 : ℝ) := by simpa only [RatInterval.Contains,Rat.cast_div,Rat.cast_intCast,Rat.cast_neg,Rat.cast_ofNat] using h154.2
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0:ℝ)<(103191/125000 : ℝ)).trans_le h24Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h50Hi.trans_lt (by norm_num : (14584424464233/10000000000000 : ℝ)<(2:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h48Hi.trans_lt (by norm_num : (4607184307207/5000000000000 : ℝ)<(1:ℝ)))
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using ((by norm_num : (0 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo)
  · simpa only [affineScalarQ, normalizedCyclicB, normalizedCyclicC, cyclicA, cyclicB, cyclicExponentRateA, cyclicExponentRateB, scaledCyclicExponentRate, scaledEnvelopeExponentRate, scalarEnvelopeRoot, pow_two, show |(1:ℝ)-(21593/25000 : ℝ)|=(3407/25000 : ℝ) by norm_num, show |(2:ℝ)-(21593/25000 : ℝ)|=(28407/25000 : ℝ) by norm_num, show (1:ℝ)/(76/25 : ℝ)=(25/76 : ℝ) by norm_num] using (h154Hi.trans ((by norm_num : (1361442360291/2500000000000 : ℝ)≤(7658360390221/2500000000000 : ℝ)).trans h116Lo))
theorem affine_scalar_bandLower300MixedOrdinary76d25To61d20 (p : ℝ) (ha : (76/25 : ℝ)≤p) (hb : p≤(61/20 : ℝ)) :
    1<affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p ∧ affineFrameK (76/25 : ℝ) (11069/10000 : ℝ) (0 : ℝ) p<cyclicConstant p ∧
    0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p ∧ affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p<1 ∧ scalarEnvelope p (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) p)<cyclicConstant p ∧
    (69671/100000 : ℝ)*(3:ℝ)^(1/p)≤1 := by
  have hRates : ∀ x ∈ Icc (76/25 : ℝ) (61/20 : ℝ),
      0<affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x ∧
      normalizedCyclicB x (21593/25000 : ℝ)<2 ∧
      scalarEnvelopeRoot x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x)<1 ∧
      (0 : ℝ)≤scaledCyclicExponentRate x (21593/25000 : ℝ) ∧
      scaledEnvelopeExponentRate x (affineScalarQ (76/25 : ℝ) (103191/125000 : ℝ) (0 : ℝ) x) (0 : ℝ)≤
        scaledCyclicExponentRate x (21593/25000 : ℝ) := by
    intro x hx
    exact localReplay434_rateCell0 x hx.1 hx.2
  obtain ⟨hK,hE⟩ := affine_frame_scalar_bounds_of_rates (by norm_num) (by norm_num) (by norm_num)
    ⟨ha,hb⟩ localReplay434_anchorFacts.1 localReplay434_anchorFacts.2.1 hRates
  have hInv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<(76/25 : ℝ)) ha
  have hChange := sub_nonneg.mpr hInv
  have hQ := (hRates p ⟨ha,hb⟩).1
  have hPow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) hInv
  refine ⟨?_,hK,hQ,?_,hE,?_⟩
  · unfold affineFrameK
    linarith only [hChange]
  · unfold affineScalarQ
    linarith only [hChange]
  · exact (mul_le_mul_of_nonneg_left hPow (by norm_num : (0:ℝ)≤(69671/100000 : ℝ))).trans localReplay434_anchorFacts.2.2

end HlawkaSchatten.MiddlePrimal
end

section
open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

theorem supportGridValid310SharedP61D20N64 : supportGrid310SharedP61D20N64.Valid (61/41:ℚ) (61/41:ℚ) := by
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

private def localReplay436_supportWords : Array ℕ := #[438026219062478310366167388117462634516088042581538336764432508740190841939390265647670080410316364195081589161116126244384603916842507003652234365827227059201308851352103428717347474015730317955182566593504070116696567184637408134289985393476801880911352690861333263377952484139546209377202014652211901917585538531887821155155543936223329304303080111566643591898912786013389680204632629181070553187558994061571977,
  773039003906413921039164220061571293005151196427176576015099383390947156509336940821877773160239443897955949484606647514884410740307555545019148172244565753663474317746186166080579175039749416725409665677856811874504328926834247129964078881036586326202796058750558266766329433157908901797837581211570313665333057239277223912884444188495820816504383429477294016681291812255843275140243031499316007074952535174104304,
  223934216499950236245396814189082097717835952958521657558255128873287171472639389427883617699555442374976473964977050894080598302364179770311053393375162143972017760976276412127150157036638820751573038844629488092165403045770772705966560888489468416679845637311840630497479861254805567346341096714779603692463480576258182594539038733324396103847854249640196829590670978103088528504159606776071789209868862321783261,
  5222823913671170632669500]

private def localReplay436_model : ClippedChartReplay 64 49 7 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![false,true,false],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay436_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(9712124830173/10000000000000:ℚ),(168130729647/1250000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay436_tree : ClippedChartTree 49 7 1 :=
  .split 2 false
  (.split 0 false
  (.split 1 false
  (.split 0 false
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 3161433794249300833283122648846367379813530540409854758110750305486662124250923013425815460971862900026256899343344398275535783248390907436247390698333076043647674700965701090412300298817709924524499872296078337438073409805135470262524169657069698 (-455154462469960763943/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3133189022801151971758011303663124021997678181184355948601885426822726126157427869878245067099765506421021648247724971962741519906256121618110782413679190360988310374598228907568690053544109346212262714370092107145929942530428304232522902290419840 (-56386005027165878193/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3133093456609924486637839772454949295512441670306864472575538456647288048844566183676668409113618879669150573468834923974047254133429504293358064881873437552790868024540727401391231339138805993132885173591084485349373086326011396998080935673122946 (-112768568967781783299/31250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3146102830909267220526023246767509467527054675352172968679465059352874776217237864362125847937306549642059291914242132280410781372162525207509761982123647554482984508691313634485482703026678543227956876162341380810831650081260786021858700185813122 (-45294724403509633473/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3056051009476979599594082865310983042794523840186325989047570453147978563952960733314313093545946853448072201229344636423069306839529305455421835489849204796142859651219822798932260643553585695993279044217637780910025468243807368683737270657589378 (-175992961528247189559/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3099445796232876820284478165803630304486413647538406402420223988259131660370691409592435853237217090985754856097895513587594605688100359287433448970351361062681062702972104773711189762228257591597302991894756889032462833216571079916958692504215812 (-17849199665536075611/5000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3146741657948254434172515500702004114740762894828913393945520647287421151934227010094267703806990109627209704329440957137248159757904259924028808979605814182465670106144129980258902593806162127574587235275016836106931386276207018774556621161648258 (-11325980461148133213/3125000000000000000:ℚ) true))

private theorem localReplay436_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay436_model.capPower j) (localReplay436_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay436_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤49) (j : Fin n) :
    Fin 49 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay436_supportThrough32 : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay436_model.core.support (localReplay436_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_supportThrough49 : ∀ j : Fin 17,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 17,((localReplay436_model.core.support (localReplay436_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay436_support_checked : ∀ j,((localReplay436_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay436_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay436_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h49 : j.val<49
  · let offset : Fin 17 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay436_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay436_supportThrough49 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay436_tree_checked : localReplay436_tree.check localReplay436_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed388Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay436_model.core.parameters p X localReplay436_model.core.orders localReplay436_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay436_model.core.signs i (localReplay436_model.core.orders i 0))
    (bank : ∀ j,(localReplay436_model.bank j).eval (chartPoint p X)≤(localReplay436_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay436_model.core.orders localReplay436_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay436_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay436_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay436_model,asRow,Row.eval]
    simp
  exact localReplay436_tree.sound ⟨hCore,localReplay436_cap_checked,bank⟩ ranges localReplay436_tree_checked

theorem exclude300Mixed388Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (388:Fin 409)).1 (representativePattern (388:Fin 409)).2) : False := by
  rw [show representativePattern (388:Fin 409)=(localReplay436_model.core.orders,localReplay436_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay436_model.core.parameters.k:ℝ) (localReplay436_model.core.parameters.A:ℝ)
      (localReplay436_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay436_model.core.orders localReplay436_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay436_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay436_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay436_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay436_model.core.parameters.firstTail:ℝ)+(localReplay436_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay436_model.core.signs i (localReplay436_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed388Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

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

private def localReplay437_supportWords : Array ℕ := #[963092922762148588774053007979501863782760733820886856614556454840235256738642822532148887806076703594622611848756522908194285407108140443326732042126795197874221320713880738747917094538630802887887869987914438974217903017156584187121671867055091054467411416882105359108976590170602235857896887820800080844062568132731567135154606705573727019691039144721350858302242034428987266795601067168804201448809153815811605,
  410474864513092096772403389481399786084906954266431841632794905001864552116863490968421552910937861157336614124809761138453526481846016401345936286276932526290182009899679827597515704323406085684994066938614301885430102915158471225996576649364697851658416532655429147941728240978565859297975259083623981409694190865145747865479503689014399043131398383185110607097667219689710459745371776923589628175359802804483712,
  28908432200331769752727004073466838022510905091355274524406033793611869769768868169323988098248340847411226062363310003712801384095447473899425334061863313303503588634588271059382383891426468029225580652800854356592246043100530274594037414204700808265000225591977467232356596530473675606084436119460385519619737]

private def localReplay437_model : ClippedChartReplay 64 44 7 1 where
  core := ⟨⟨(27331/25000:ℚ),(2525301/1000000:ℚ),(693361/1000000:ℚ),(51984209979/200000000000:ℚ),(14586281633/80000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP301D100N64 (by decide) (301/201:ℚ) localReplay437_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20020955763/250000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(51814396473/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9434026652953/10000000000000:ℚ),(617787743521/2500000000000:ℚ),(51285655083/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10772173450161/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7121851197247/10000000000000:ℚ),(1639283959007/2500000000000:ℚ),(3717543349/50000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(2599210498949/10000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2050406932893/2500000000000:ℚ),(2198791383689/5000000000000:ℚ),(14586281633/80000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(156250000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(156250000001/10000000000000:ℚ),(156250000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1250000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1250000000001/10000000000000:ℚ),(1250000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ)]

private def localReplay437_tree : ClippedChartTree 44 7 1 :=
  .split 1 false
  (.split 2 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3090098672579204999762113929282624874387747421136306521489713926925523454064159374641463801651256241347954150843988801926309671902527030974861391661168950003426680081996287848086853298948280215810876478633849777116635776300415112250495032829919362 (-444884295704635384647/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3035981979084550661414801748681693764421235353353126995012929172837580102153096344643506579521313932224421669031077004015120698849687411335144443007683252499540189679112650973778044418087597995233813532547846561872562793835898805928522084055371904 (-109273264753397673/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2882777366911526276994517540946621070037342321727327934852874202324210940440677979505859541247346049712533876299839388393421307424937268553504676903982966288787486717945917941482919819090406634276669460219397153443530761259011578131065250493165698 (-33202883597070819/10000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2781438316141843925224650120743259779682929359599760563683996731860698897752918872990290122245680458677081951343912260837046685258562436794608415147075008859020091318394039907865522500663229262955095658458804194855111956286968814965341075759788160 (-100111543893022119/31250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3082600672677951180299743224179177975827720470969089766638186247322384998296958062837309946412223278062991847831468184833745064130680537492005909384602065066353790714328459276394249100924469892530172001222443959710998674478297854611861838328889605 (-44380479287729499/12500000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2944266904802161680650306321363595216593708181932805044186169151134062253262495898400442680236304956948550400499062286751250483213836413859703143546235946995157948289031153402526493757564986598700432514717213245921146670392266178779051095635865730 (-847777525521957/250000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3054627023738520113856071204243410713144554338097013528010940389428812129586425681306305787562335238723798533200881909233086593283210472908781295239657219453551135674769514271302416328785327772188824804925489836129721912607472913148993628034433285 (-3518219129091358089/1000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3024025421751524035540862511527257042704880933390987244168939320805069175013948531091236649030770535698138098277230671237481384553330511555482368067161293085304022680560776687053658811820840444370072851078246578647395291582830398616742751219089669 (-870743317074776097/250000000000000000:ℚ) true))

private theorem localReplay437_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay437_model.capPower j) (localReplay437_model.caps j) (3:ℚ) := by
  decide +kernel

private def localReplay437_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤44) (j : Fin n) :
    Fin 44 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay437_supportThrough32 : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay437_model.core.support (localReplay437_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_supportThrough44 : ∀ j : Fin 12,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  have packed : ∀ j : Fin 12,((localReplay437_model.core.support (localReplay437_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay437_support_checked : ∀ j,((localReplay437_model.core.support j).witness).Valid supportGrid310SharedP301D100N64 (301/201:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay437_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay437_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h44 : j.val<44
  · let offset : Fin 12 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay437_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay437_supportThrough44 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay437_tree_checked : localReplay437_tree.check localReplay437_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed391Ordinary3d1To301d100ProjectionSupport16 (p : ℝ) (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay437_model.core.parameters p X localReplay437_model.core.orders localReplay437_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay437_model.core.signs i (localReplay437_model.core.orders i 0))
    (bank : ∀ j,(localReplay437_model.bank j).eval (chartPoint p X)≤(localReplay437_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay437_model.core.orders localReplay437_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(3 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay437_model.core p (3:ℚ) (301/100:ℚ) (301/201:ℚ) supportGrid310SharedP301D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP301D100N64,localReplay437_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay437_model,asRow,Row.eval]
    simp
  exact localReplay437_tree.sound ⟨hCore,localReplay437_cap_checked,bank⟩ ranges localReplay437_tree_checked

theorem exclude300Mixed391Ordinary3d1To301d100Projection {p : ℝ} (hL : (3 : ℝ)≤p) (hU : p≤(301/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix) (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (391:Fin 409)).1 (representativePattern (391:Fin 409)).2) : False := by
  rw [show representativePattern (391:Fin 409)=(localReplay437_model.core.orders,localReplay437_model.core.signs) by decide +kernel] at ordered
  have chartFrame := orderedChart_at_lower300_of_constants (a:=(3 : ℝ)) (k:=(27331/25000 : ℝ)) (A:=(2525301/1000000 : ℝ))
    (by norm_num) hL (by norm_num [lower300K]) (by norm_num [lower300Q]) ordered
  have fixed : OrderedChart p (localReplay437_model.core.parameters.k:ℝ) (localReplay437_model.core.parameters.A:ℝ)
      (localReplay437_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs := by
    change OrderedChart p (((27331/25000:ℚ):ℚ):ℝ) (((2525301/1000000:ℚ):ℚ):ℝ) (((693361/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay437_model.core.orders localReplay437_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay437_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((27331/25000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay437_model.core.parameters.A:ℝ)<3 := by
    change (((2525301/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay437_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((693361/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)=(251984209979/200000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)=(251984209979/200000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay437_model.core.parameters.firstTail:ℝ)+(localReplay437_model.core.parameters.secondTail:ℝ)=(576899828123/400000000000 : ℝ) := by
    change (1:ℝ)+(((51984209979/200000000000:ℚ):ℚ):ℝ)+(((14586281633/80000000000:ℚ):ℚ):ℝ)=(576899828123/400000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (3 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(251984209979/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(3:ℚ)) ⟨251984209979, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(576899828123/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(3:ℚ)) ⟨576899828123, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(3 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(301/100 : ℝ))≤(((2082629011411/2000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(301/100 : ℝ)=(60100/1631119 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2082629011411/2000000000000:ℚ)) (p:=(60100/1631119:ℚ)) ⟨3, 2, 1⟩ ⟨2082629011411, 2000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay437_model.core.signs i (localReplay437_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed391Ordinary3d1To301d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(-2082629011411/2000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2082629011411/2000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(301/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2082629011411/2000000000000:ℚ) comparison growth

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

private def localReplay438_supportWords : Array ℕ := #[343194758613768684028572808087724005754238482685504612179173085576531251192819729518550670036070848701232423693079111110555178638519326721142773328343070776797086640734736750889659191043943324508482283817907809016523708826362208127202827876485041975153070908360550652911892733080026625128023026730128314002133030711791592925870357808074895874992100850009201595740145665985091302992876871852188754893158842631153213,
  443797876251210397938701475643651623645392498119466989833448257807600480908942971325501023433551632883980940693947425601092199898406630318599228635798023181124211736677798696600985434024808562146473817169556918036533355497128988966454631909749492487073873801730606034161788371159326965793088157701723855982501677843672136149126657309243425697402236165746295402392736417084621245587335911863729130689003676704102292,
  169698942059690001216787057656670186855253522098739704596372130460872613013691097570358979271930154400131770900331848035601572315889830040837109752280589802885460516258296339007392164920974860012767221392054598634246301667432024548911718777234456864466658111607931984919565716888984501345978364020832406068217321891665103859448468146718958612392751968595947523881]

private def localReplay438_model : ClippedChartReplay 64 46 7 1 where
  core := ⟨⟨(3427/3125:ℚ),(1256409/500000:ℚ),(138841/200000:ℚ),(2589542994737/10000000000000:ℚ),(226927076309/1250000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP151D50N64 (by decide) (151/101:ℚ) localReplay438_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(99102588161/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50934458411/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9438143979273/10000000000000:ℚ),(612790479139/2500000000000:ℚ),(50420861179/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10764566659909/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7124173714609/10000000000000:ℚ),(818059159509/1250000000000:ℚ),(5752442301/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161846437171/625000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8203277710553/10000000000000:ℚ),(548283160523/1250000000000:ℚ),(226927076309/1250000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(77049430039/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(77049430039/5000000000000:ℚ),(77049430039/5000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1241365619297/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1241365619297/10000000000000:ℚ),(1241365619297/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay438_tree : ClippedChartTree 46 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3107567255483604679383410518967148967569086892996204790662449562554396262075645368337802093713666608051681615307051466791387759791184366638670034482439597252084770236746461711687862542106940217135841992532144841734426961150246220268130825590894722 (-27962453218039341423/7812500000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3051988365402159009802564585351394983368390603957951771977111473304485032615410217148880685249654853568184038927096937167429001123717367452890824734171590703959008841841869769719423300757483975136050075210107153910345775699961692628158803777052800 (-878795017677971559/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2903595637285055800283673101613975392919204204405404753624486808684852223512235250040452173553173451649058518583849054044702403658641355529890024437117435098939575195349478174230747809063767253992290084862454416158377744972361124543816897633230978 (-41803326944554752207/12500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2796620942207677955547962367948827805624252176810313793802710408752986378161526887176878226157442504569484924063043228934475181332993591657472046551049596592533075743200865969815777450401070709530605050925998158329885321579548034987560748625010816 (-805264068817739019/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3101756784172497303447119159934640737092324895119468616713469400979759056474675665450438146215797724485040230872844795727531994733753277734275792665032073335086238185385403145292083916273590605720614347932329266205376896770679110037901587109642501 (-446562710351205801/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2964851872811334399444541915685464501707414810864481503805019753352420726687863619232787600369390177986109171915741855073491471607202883943195715083101324505870028024001193057941882553188882362000561496280997112235095226362436519776857064510455938 (-853704756056170467/250000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2955167311161654815032512001300955313968039242733526406270559149805986226371130922735637466165992265733351716014326602043738379940644316729779313462613113853978575503153153248143285738608373014791785314676527138548941518257862003104144266858856709 (-170183239293173883/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3083800316196447899248594334916904574605824290878988144250592661124936016165287298334551584672104545510242463434409248210424836259950460400906281652506600502296326576395756987123269218460733901040240614101389163808169527428448447287232563512729730 (-110994375602892370491/31250000000000000000:ℚ) true))

private theorem localReplay438_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay438_model.capPower j) (localReplay438_model.caps j) (301/100:ℚ) := by
  decide +kernel

private def localReplay438_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤46) (j : Fin n) :
    Fin 46 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay438_supportThrough32 : ∀ j : Fin 32,((localReplay438_model.core.support (localReplay438_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay438_model.core.support (localReplay438_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay438_supportThrough46 : ∀ j : Fin 14,((localReplay438_model.core.support (localReplay438_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  have packed : ∀ j : Fin 14,((localReplay438_model.core.support (localReplay438_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay438_support_checked : ∀ j,((localReplay438_model.core.support j).witness).Valid supportGrid310SharedP151D50N64 (151/101:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay438_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay438_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h46 : j.val<46
  · let offset : Fin 14 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay438_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay438_supportThrough46 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay438_tree_checked : localReplay438_tree.check localReplay438_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed391Ordinary301d100To151d50ProjectionSupport16 (p : ℝ) (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay438_model.core.parameters p X localReplay438_model.core.orders localReplay438_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay438_model.core.signs i (localReplay438_model.core.orders i 0))
    (bank : ∀ j,(localReplay438_model.bank j).eval (chartPoint p X)≤(localReplay438_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay438_model.core.orders localReplay438_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(301/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay438_model.core p (301/100:ℚ) (151/50:ℚ) (151/101:ℚ) supportGrid310SharedP151D50N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP151D50N64,localReplay438_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay438_model,asRow,Row.eval]
    simp
  exact localReplay438_tree.sound ⟨hCore,localReplay438_cap_checked,bank⟩ ranges localReplay438_tree_checked

theorem exclude300Mixed391Ordinary301d100To151d50Projection {p : ℝ} (hL : (301/100 : ℝ)≤p) (hU : p≤(151/50 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (391:Fin 409)).1 (representativePattern (391:Fin 409)).2) : False := by
  rw [show representativePattern (391:Fin 409)=(localReplay438_model.core.orders,localReplay438_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(301/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary301d100To151d50 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(138841/200000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(418803/500000 : ℝ)=(1256409/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay438_model.core.parameters.k:ℝ) (localReplay438_model.core.parameters.A:ℝ)
      (localReplay438_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs := by
    change OrderedChart p (((3427/3125:ℚ):ℚ):ℝ) (((1256409/500000:ℚ):ℚ):ℝ) (((138841/200000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay438_model.core.orders localReplay438_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay438_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((3427/3125:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay438_model.core.parameters.A:ℝ)<3 := by
    change (((1256409/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay438_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((138841/200000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)=(12589542994737/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)=(12589542994737/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay438_model.core.parameters.firstTail:ℝ)+(localReplay438_model.core.parameters.secondTail:ℝ)=(14404959605209/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2589542994737/10000000000000:ℚ):ℚ):ℝ)+(((226927076309/1250000000000:ℚ):ℚ):ℝ)=(14404959605209/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (301/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12589542994737/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(301/100:ℚ)) ⟨12589542994737, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14404959605209/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(301/100:ℚ)) ⟨14404959605209, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(301/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(151/50 : ℝ))≤(((10425690362057/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(151/50 : ℝ)=(31050/818269 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10425690362057/10000000000000:ℚ)) (p:=(31050/818269:ℚ)) ⟨3, 2, 1⟩ ⟨10425690362057, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay438_model.core.signs i (localReplay438_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed391Ordinary301d100To151d50ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(-10425690362057/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10425690362057/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(151/50 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10425690362057/10000000000000:ℚ) comparison growth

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

private def localReplay439_supportWords : Array ℕ := #[563958498608616525847971854838427093190369055518798367996844914761570142967400898463501830787266510097194713732238834031528921806961148871098172399633801321675135855218457314677516556201366566118107383752490270361319535474133091428315453703916035322850547092681435306258536270866136729316249219630295868315413804688012206799410507640799407738213150734739778396232695810058411004191896351727787523316631053019794604,
  395668806764560315442344703855469685328966510824736027790182853913102924790056094267417356092256870272573219072042852660743664276682837364980932614892650968190689363733683433377574310813083718221747237862428604964221869495894202625072765639417475931716394346833236744512924034128389084967060083067277658810283038568259113234706282122130624050037832471267861416954876344053979030004708363696620069051404543326496310,
  147557707807044256923769644665627614427035887152148534267719685661936632830144117680693653771578685770571027685894587968642954152743685746639978862406425381545273105709493686607939733987417034178409273367623612701921811768391069623462325148430436807758124380097095732480426124488806791]

private def localReplay439_model : ClippedChartReplay 64 43 7 1 where
  core := ⟨⟨(22001/20000:ℚ),(1250271/500000:ℚ),(173761/250000:ℚ),(2579946858193/10000000000000:ℚ),(903806946423/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP303D100N64 (by decide) (303/203:ℚ) localReplay439_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(392445909367/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(50069982653/2500000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4721119666053/5000000000000:ℚ),(151957662637/625000000000:ℚ),(49571099231/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(672315176979/625000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8204944960543/10000000000000:ℚ),(87500037953/200000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161246678637/625000000000:ℚ),(903806946423/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7126524912289/10000000000000:ℚ),(3265920997079/5000000000000:ℚ),(45574615287/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(75988667767/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(75988667767/5000000000000:ℚ),(75988667767/5000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1232790880617/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1232790880617/10000000000000:ℚ),(1232790880617/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ)]

private def localReplay439_tree : ClippedChartTree 43 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3125789402159713930327002423709469697623154258047537413673516362258094360378934772153872289205800199962964309671779835328840482315250009276218453995496854726064095649570657305909521457375185839824374107723302171102054498335189695711997182657929344 (-180009087845398394127/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3074282350719865474447189700604393966009629002024352171743774456642553954490923656057908582104260795470159839855802336981012537639433355831549720392714414563957258877781143160771973180873821022386277871101371575054600842892772360684389713993744514 (-177042876073533411141/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2956028839463927961710726514203350076398261695933730203900810365289348164820811942188917668998945016203865104511796666295347411594725887695689697872666196237258735300194501264250502080930744854569194356115918200748773869647807953889199441635954818 (-85116426138802619283/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2803971829040506223156938828876822809350818689333385084365633416474585916051448905279990483477682637315582426892027301683304354055777908612691980148033710264036533317060107177449934545785419917336097849280194006051177291140532686308930889047453824 (-161476142843036391/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3113114652787789937288260516475492798967430232420067205282503202639104151224191692209235433464430060281265975777909527909889826303220492039571504155115727962523465067718250537119568822967882215818038347083515885345412538540026298951280586600251653 (-89639581296532701/25000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2989879223107893648147073000743405289061872577932492616438164417538800568990145359780348889973522386267488174618078539054746492776071042822718250853255455561444715875543606848339721043523674092131687687532352624251020701338740243494511164143993093 (-344364482144093157/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2971137049446813625635724872169989233195589046213703403692299418225678052399783872943423314041128182965654590492150155210134696129274751686362484482929379366141379703864825936157572060038817518560935208847532097258651516092225752538548978341310594 (-427757266718886447471/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3109323600066453055113027923675410915495191945626062166985509375026480239694955658083285772219434533609013264148423994139203486680896307519315988982961660117195120732648768879605641917565559660222055419107701342604186755477398867354054053585780997 (-2797825671347837031/781250000000000000:ℚ) true))

private theorem localReplay439_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay439_model.capPower j) (localReplay439_model.caps j) (151/50:ℚ) := by
  decide +kernel

private def localReplay439_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤43) (j : Fin n) :
    Fin 43 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay439_supportThrough32 : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay439_model.core.support (localReplay439_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_supportThrough43 : ∀ j : Fin 11,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  have packed : ∀ j : Fin 11,((localReplay439_model.core.support (localReplay439_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay439_support_checked : ∀ j,((localReplay439_model.core.support j).witness).Valid supportGrid310SharedP303D100N64 (303/203:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay439_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay439_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h43 : j.val<43
  · let offset : Fin 11 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay439_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay439_supportThrough43 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay439_tree_checked : localReplay439_tree.check localReplay439_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed391Ordinary151d50To303d100ProjectionSupport16 (p : ℝ) (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay439_model.core.parameters p X localReplay439_model.core.orders localReplay439_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay439_model.core.signs i (localReplay439_model.core.orders i 0))
    (bank : ∀ j,(localReplay439_model.bank j).eval (chartPoint p X)≤(localReplay439_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay439_model.core.orders localReplay439_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(151/50 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay439_model.core p (151/50:ℚ) (303/100:ℚ) (303/203:ℚ) supportGrid310SharedP303D100N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP303D100N64,localReplay439_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay439_model,asRow,Row.eval]
    simp
  exact localReplay439_tree.sound ⟨hCore,localReplay439_cap_checked,bank⟩ ranges localReplay439_tree_checked

theorem exclude300Mixed391Ordinary151d50To303d100Projection {p : ℝ} (hL : (151/50 : ℝ)≤p) (hU : p≤(303/100 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (391:Fin 409)).1 (representativePattern (391:Fin 409)).2) : False := by
  rw [show representativePattern (391:Fin 409)=(localReplay439_model.core.orders,localReplay439_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(151/50 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary151d50To303d100 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(173761/250000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(416757/500000 : ℝ)=(1250271/500000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay439_model.core.parameters.k:ℝ) (localReplay439_model.core.parameters.A:ℝ)
      (localReplay439_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs := by
    change OrderedChart p (((22001/20000:ℚ):ℚ):ℝ) (((1250271/500000:ℚ):ℚ):ℝ) (((173761/250000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay439_model.core.orders localReplay439_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay439_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((22001/20000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay439_model.core.parameters.A:ℝ)<3 := by
    change (((1250271/500000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay439_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((173761/250000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)=(12579946858193/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)=(12579946858193/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay439_model.core.parameters.firstTail:ℝ)+(localReplay439_model.core.parameters.secondTail:ℝ)=(14387560751039/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2579946858193/10000000000000:ℚ):ℚ):ℝ)+(((903806946423/5000000000000:ℚ):ℚ):ℝ)=(14387560751039/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (151/50 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12579946858193/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(151/50:ℚ)) ⟨12579946858193, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14387560751039/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(151/50:ℚ)) ⟨14387560751039, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(151/50 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(303/100 : ℝ))≤(((2609557210059/2500000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(303/100 : ℝ)=(64100/1641957 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(2609557210059/2500000000000:ℚ)) (p:=(64100/1641957:ℚ)) ⟨3, 2, 1⟩ ⟨2609557210059, 2500000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay439_model.core.signs i (localReplay439_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed391Ordinary151d50To303d100ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(-2609557210059/2500000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-2609557210059/2500000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(303/100 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (2609557210059/2500000000000:ℚ) comparison growth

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

private def localReplay440_supportWords : Array ℕ := #[1017869103335274559050192110405998581474231550810386921938443998427173973025280875019463789177511657215526396166310443476994568057454293342600661300615522921778129913018361657753898728232703124295439922288121890367461032988393691545314598816798843365056855248139851130765557847052648683543226046240533594868659882795268968291300603626464627691900247622485451850180180931938266960337213475852177881474111296660449283,
  972330721382558972346759920081340753148240860707588326666847458185116636435644607609999292194446555636794700543258964539012212427702315187482860251433379906549606247618745204396268527981792115551898762852976571331691156417603475216212442258113438558710749009815362846731755427847297195602223152265435882013120754587763162047001796149277394050286333496436539253598826098011350648168947932222248300005772310871257951,
  28124152700769213982101514218470677327498436111738704309065884775505888303676122211553752446919311206314785105209304699259355381001446645432709744503086120261101821849785425298691548507096131281457063020287374690437474212999977742375871327593564501454993538055242971264424075101185295640835142917004345802460341]

private def localReplay440_model : ClippedChartReplay 64 44 7 1 where
  core := ⟨⟨(110347/100000:ℚ),(2488467/1000000:ℚ),(695879/1000000:ℚ),(514084260941/2000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP76D25N64 (by decide) (76/51:ℚ) localReplay440_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(388525225321/5000000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(49220685683/2500000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4723156324513/5000000000000:ℚ),(301454018329/1250000000000:ℚ),(48736097783/2500000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2687400229477/2500000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8206629145939/10000000000000:ℚ),(2181896079383/5000000000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(20081416443/78125000000:ℚ),(1799876243523/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1782226071897/2500000000000:ℚ),(1629810468867/2500000000000:ℚ),(180537846293/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(29977003729/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29977003729/2000000000000:ℚ),(29977003729/2000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(76517210749/625000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(76517210749/625000000000:ℚ),(76517210749/625000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ)]

private def localReplay440_tree : ClippedChartTree 44 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.split 1 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3143385041995377819461308356014506810880661903292057414509882361270807128697576756285798896660736613540668679181935154880115969458066605102687621575332852664553214693344113081111326407910461705029912111446275795899627802331163064803071216406589568 (-226277986269175118739/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3086274227691841005660720387740447768340751039379430934275330464673464589839918043564420327529204993008713301110774256596419365471028398086741446755564439701137376654594717072274548517207744198016021296966061446273259329707598511886862385152761986 (-444333666544428304983/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2971313882063941959368854705572252244519405649275353344825881477522681790842577147122621409802707746192687306335085070760559451948769499405515460547699091112869914216472062968925508732438476516673291839171233413466651238020938862073780262524883074 (-171113094580203923517/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2818032535631077403237151032097738248143129693912363806395371801534058328618036320277490546857624405942223217430708410780864329690822097957915253818836306723117137033307544399232488275235452726229475231580595782200006268322261459745254432251469952 (-1622858704723682877/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3129492859050826441946397808496231403239696610820716040151402476275980729406621950352971721747111132548263686714993425101617832199138830516455123115592905362160193220007223795457988027525142175188014267287107746781216640538576101315260095426167045 (-1802223568079815767/500000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003127864518878658875315944711767640971442347372460416527709900425850143073797965370602500521527702900071307972126302860748992458991687043739787158182580212016645798954325265333350796695460004980855513624005919153171312698147439094144789235335429 (-345890418342163413/100000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 2987623324428138724408932795173609368746610527015753284775423818166990045344224693341454159177577548109655562550293758407031996654176830623863097184369234892367845993290890835067945299685616118995798782727787850047058951482252482849158161058242690 (-430130821462103781/125000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3124177618046016468652371240736392739101858533758982312261510450809690843255294584302788711199583702420850644539575463002409371911866504424121361708491599113277494827987346244098028251887311648170359031670959275396113254775811182827293959674364165 (-1799162589251957122071/500000000000000000000:ℚ) true))

private theorem localReplay440_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay440_model.capPower j) (localReplay440_model.caps j) (303/100:ℚ) := by
  decide +kernel

private def localReplay440_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤44) (j : Fin n) :
    Fin 44 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay440_supportThrough32 : ∀ j : Fin 32,((localReplay440_model.core.support (localReplay440_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay440_model.core.support (localReplay440_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay440_supportThrough44 : ∀ j : Fin 12,((localReplay440_model.core.support (localReplay440_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  have packed : ∀ j : Fin 12,((localReplay440_model.core.support (localReplay440_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay440_support_checked : ∀ j,((localReplay440_model.core.support j).witness).Valid supportGrid310SharedP76D25N64 (76/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay440_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay440_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h44 : j.val<44
  · let offset : Fin 12 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay440_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay440_supportThrough44 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay440_tree_checked : localReplay440_tree.check localReplay440_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed391Ordinary303d100To76d25ProjectionSupport16 (p : ℝ) (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay440_model.core.parameters p X localReplay440_model.core.orders localReplay440_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay440_model.core.signs i (localReplay440_model.core.orders i 0))
    (bank : ∀ j,(localReplay440_model.bank j).eval (chartPoint p X)≤(localReplay440_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay440_model.core.orders localReplay440_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(303/100 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay440_model.core p (303/100:ℚ) (76/25:ℚ) (76/51:ℚ) supportGrid310SharedP76D25N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP76D25N64,localReplay440_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay440_model,asRow,Row.eval]
    simp
  exact localReplay440_tree.sound ⟨hCore,localReplay440_cap_checked,bank⟩ ranges localReplay440_tree_checked

theorem exclude300Mixed391Ordinary303d100To76d25Projection {p : ℝ} (hL : (303/100 : ℝ)≤p) (hU : p≤(76/25 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (391:Fin 409)).1 (representativePattern (391:Fin 409)).2) : False := by
  rw [show representativePattern (391:Fin 409)=(localReplay440_model.core.orders,localReplay440_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(303/100 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary303d100To76d25 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(695879/1000000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(829489/1000000 : ℝ)=(2488467/1000000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay440_model.core.parameters.k:ℝ) (localReplay440_model.core.parameters.A:ℝ)
      (localReplay440_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs := by
    change OrderedChart p (((110347/100000:ℚ):ℚ):ℝ) (((2488467/1000000:ℚ):ℚ):ℝ) (((695879/1000000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay440_model.core.orders localReplay440_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay440_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((110347/100000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay440_model.core.parameters.A:ℝ)<3 := by
    change (((2488467/1000000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay440_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((695879/1000000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)=(2514084260941/2000000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)=(2514084260941/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay440_model.core.parameters.firstTail:ℝ)+(localReplay440_model.core.parameters.secondTail:ℝ)=(3592574387057/2500000000000 : ℝ) := by
    change (1:ℝ)+(((514084260941/2000000000000:ℚ):ℚ):ℝ)+(((1799876243523/10000000000000:ℚ):ℚ):ℝ)=(3592574387057/2500000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (303/100 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2514084260941/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(303/100:ℚ)) ⟨2514084260941, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3592574387057/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(303/100:ℚ)) ⟨3592574387057, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(303/100 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(76/25 : ℝ))≤(((5225335931909/5000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(76/25 : ℝ)=(16525/411844 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(5225335931909/5000000000000:ℚ)) (p:=(16525/411844:ℚ)) ⟨3, 2, 1⟩ ⟨5225335931909, 5000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay440_model.core.signs i (localReplay440_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed391Ordinary303d100To76d25ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(-5225335931909/5000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-5225335931909/5000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(76/25 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (5225335931909/5000000000000:ℚ) comparison growth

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

private def localReplay441_supportWords : Array ℕ := #[374137473691064775507716337082820428615617274607098959929105942008847752497518415333223671811448420667725704549215432148189516607485789045660595526165378064874760876113365736717923547483798733558931917321293081702425690414291137288122602122873113989508515704643943614442504998585946287612980955690447705478600520447191297088392682157787055172581770633669650377904321631943516342319947146017104604742201661269786799,
  935253763653006143408585522206027438000117600801502530887951587589537846724425667726010471226693643154056599121508853066261893919049049294013482905920919790253516504195761552062139472981832535537079171701794446187512753627693476552646220484757147648699218037707217776833041452526231897143426518683666890619503632984182773537793316668164075608214717917289457449092448085403116117823767316411502124490529500748558126,
  1688641817388152454280491277468028963380035532381459753031813008667185065323733831900632081907823350441628488512455084261733275010]

private def localReplay441_model : ClippedChartReplay 64 37 7 1 where
  core := ⟨⟨(11069/10000:ℚ),(309573/125000:ℚ),(69671/100000:ℚ),(512193112217/2000000000000:ℚ),(896101433863/5000000000000:ℚ)⟩,![![0,1,2],![1,2,0],![2,0,1]],![![true,true,true],![true,false,true],![true,false,false]],
    (fun j => decodeChartSupport supportGrid310SharedP61D20N64 (by decide) (61/41:ℚ) localReplay441_supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9616193719/125000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24193144733/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8208329936437/10000000000000:ℚ),(544079453081/1250000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(640241390271/2500000000000:ℚ),(896101433863/5000000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1890072774581/2000000000000:ℚ),(299011208281/1250000000000:ℚ),(4791559053/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(10742239887089/10000000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(7131311345367/10000000000000:ℚ),(1626668201697/2500000000000:ℚ),(44699017291/625000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(147821507301/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147821507301/10000000000000:ℚ),(147821507301/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(607909342133/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(607909342133/5000000000000:ℚ),(607909342133/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ)]

private def localReplay441_tree : ClippedChartTree 37 7 1 :=
  .split 2 false
  (.split 1 false
  (.split 2 true
  (.split 2 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 3161522405909850558238276472281447259902999702752876314119313274949265137678845817865779756169481049817347168507239008282415919805589095141771946899914422001412448397780716332783568192277850472670045834370133545009833520192369647036279120809754754 (-364133790511604813547/100000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2832514603430556968946243998892644651038396562958424551823084137346226232194110195133758875667944723999002311503772129893158649079284588191520512659334210969882520252810892658056417043866997104848611421713319901399137098603940859564390270201311360 (-163119870136443111663/50000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3147617121358815601372271437144572671318507376022308762234848186258107198358312868306385311017231617059298660484581410909162096195037086703319510739487875255514057826200468263735562260540851829373741258041824633044093388288797135782549501801988355 (-181266104952527181/50000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3015405033530242194337955935271427607101933295918453537059750373354760335561831533524619187806312372358208779903376107254753189623883890635290533339314848282084423428184257904743635515533437592031086620111598026278520100426628957900133766131417347 (-54266322047666342721/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3003665681557980861047779255986320576802866583533060976817248466395842770511014509257408155667706655524094439549931167904853581764957449949512918275167204011983908047887952109021905290774133109537527258515705966818341472404388989546568226664464512 (-86488089013545033159/25000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 3138541016026135865666357806957905997304113666930474446824533474295970118702845682157220463212674346426181430603905956880777480923685563811886971070176795752614872542709521495572434243159165839255692686220599031690148190920744972742635696497164547 (-18074342329259169/5000000000000000:ℚ) true))

private theorem localReplay441_cap_checked : ∀ j,ClippedCapPowers.Valid (localReplay441_model.capPower j) (localReplay441_model.caps j) (76/25:ℚ) := by
  decide +kernel

private def localReplay441_supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤37) (j : Fin n) :
    Fin 37 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem localReplay441_supportThrough32 : ∀ j : Fin 32,((localReplay441_model.core.support (localReplay441_supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 32,((localReplay441_model.core.support (localReplay441_supportIndex 0 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay441_supportThrough37 : ∀ j : Fin 5,((localReplay441_model.core.support (localReplay441_supportIndex 32 (by decide) j)).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  have packed : ∀ j : Fin 5,((localReplay441_model.core.support (localReplay441_supportIndex 32 (by decide) j)).witness).PackedValid := by decide +kernel
  intro j
  exact decodeChartSupport_valid_of_packed (packed j)

private theorem localReplay441_support_checked : ∀ j,((localReplay441_model.core.support j).witness).Valid supportGrid310SharedP61D20N64 (61/41:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h32 : j.val<32
  · let offset : Fin 32 := ⟨j.val-0,by omega⟩
    have atIndex : localReplay441_supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := localReplay441_supportThrough32 offset
    rwa [atIndex] at valid
  by_cases h37 : j.val<37
  · let offset : Fin 5 := ⟨j.val-32,by omega⟩
    have atIndex : localReplay441_supportIndex 32 (by decide) offset=j := by
      apply Fin.ext
      change 32+(j.val-32)=j.val
      omega
    have valid := localReplay441_supportThrough37 offset
    rwa [atIndex] at valid
  omega

private theorem localReplay441_tree_checked : localReplay441_tree.check localReplay441_model (tailRatioRanges (1:ℚ))=true := by
  apply ClippedChartTree.check_of_checkList
  decide +kernel

theorem numeric300Mixed391Ordinary76d25To61d20ProjectionSupport16 (p : ℝ) (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ)) (X : Matrix3)
    (chart : ChartFacts localReplay441_model.core.parameters p X localReplay441_model.core.orders localReplay441_model.core.signs)
    (mainPos : ∀ i,0<signedPair X localReplay441_model.core.signs i (localReplay441_model.core.orders i 0))
    (bank : ∀ j,(localReplay441_model.bank j).eval (chartPoint p X)≤(localReplay441_model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X localReplay441_model.core.orders localReplay441_model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(76/25 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts localReplay441_model.core p (76/25:ℚ) (61/20:ℚ) (61/41:ℚ) supportGrid310SharedP61D20N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP61D20N64,localReplay441_support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [localReplay441_model,asRow,Row.eval]
    simp
  exact localReplay441_tree.sound ⟨hCore,localReplay441_cap_checked,bank⟩ ranges localReplay441_tree_checked

theorem exclude300Mixed391Ordinary76d25To61d20Projection {p : ℝ} (hL : (76/25 : ℝ)≤p) (hU : p≤(61/20 : ℝ))
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000 : ℝ) : (Fin 3→ℝ)→ℝ) 1)
    (P : PairSignMatrix)
    (negative : tripleDeficit p (cyclicConstant p) (pairOrbitRow P)<0)
    (ordered : OrderedChart p (lower300K p) (3*lower300Q p) (693361/1000000)
      (pairOrbitRow P) (representativePattern (391:Fin 409)).1 (representativePattern (391:Fin 409)).2) : False := by
  rw [show representativePattern (391:Fin 409)=(localReplay441_model.core.orders,localReplay441_model.core.signs) by decide +kernel] at ordered
  have hp : 1<p := (by norm_num : (1:ℝ)<(76/25 : ℝ)).trans_le hL
  have scalar := affine_scalar_bandLower300MixedOrdinary76d25To61d20 p hL hU
  simp only [affineFrameK,affineScalarQ,zero_mul,sub_zero,add_zero] at scalar
  obtain ⟨hk,kBound,hq₀,hq₁,envelope,main⟩ := scalar
  have chartFrame := orderedChart_for_certified_frame (d:=(69671/100000 : ℝ)) hp (hk.trans kBound).le kBound.le
    hq₀ hq₁ envelope (by norm_num) main ordered negative
  rw [show (3:ℝ)*(103191/125000 : ℝ)=(309573/125000 : ℝ) by norm_num] at chartFrame
  have fixed : OrderedChart p (localReplay441_model.core.parameters.k:ℝ) (localReplay441_model.core.parameters.A:ℝ)
      (localReplay441_model.core.parameters.d:ℝ) (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs := by
    change OrderedChart p (((11069/10000:ℚ):ℚ):ℝ) (((309573/125000:ℚ):ℚ):ℝ) (((69671/100000:ℚ):ℚ):ℝ)
      (pairOrbitRow P) localReplay441_model.core.orders localReplay441_model.core.signs
    simpa only [Rat.cast_div,Rat.cast_ofNat] using chartFrame
  have hk : 1<(localReplay441_model.core.parameters.k:ℝ) := by
    change (1:ℝ)<(((11069/10000:ℚ):ℚ):ℝ)
    norm_num
  have hA : (localReplay441_model.core.parameters.A:ℝ)<3 := by
    change (((309573/125000:ℚ):ℚ):ℝ)<3
    norm_num
  have hd : 0<(localReplay441_model.core.parameters.d:ℝ) := by
    change (0:ℝ)<(((69671/100000:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)=(2512193112217/2000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)=(2512193112217/2000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(localReplay441_model.core.parameters.firstTail:ℝ)+(localReplay441_model.core.parameters.secondTail:ℝ)=(14353168428811/10000000000000 : ℝ) := by
    change (1:ℝ)+(((512193112217/2000000000000:ℚ):ℚ):ℝ)+(((896101433863/5000000000000:ℚ):ℚ):ℝ)=(14353168428811/10000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (76/25 : ℝ)) (by norm_num) hL hk hd
    hA (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2512193112217/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(76/25:ℚ)) ⟨2512193112217, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14353168428811/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(76/25:ℚ)) ⟨14353168428811, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) fixed
  have hrp : (5419/2000 : ℝ)≤p := (by norm_num : (5419/2000 : ℝ)≤(76/25 : ℝ)).trans hL
  have comparison : (3:ℝ)^(1/(5419/2000 : ℝ)-1/(61/20 : ℝ))≤(((10463061899531/10000000000000:ℚ):ℚ):ℝ) := by
    rw [show (1:ℝ)/(5419/2000 : ℝ)-1/(61/20 : ℝ)=(13620/330559 : ℝ) by norm_num]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using (by have H := HlawkaSchatten.Threshold.rational_rpow_upper (x:=(3:ℚ)) (y:=(10463061899531/10000000000000:ℚ)) (p:=(13620/330559:ℚ)) ⟨3, 2, 1⟩ ⟨10463061899531, 10000000000000, 0⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have growth (i : Fin 3) : (((fun (_ : Fin 3) ↦ (1:ℚ)) i):ℝ)*lpNorm p (P i)≤lpNorm (5419/2000 : ℝ) (P i) := by
    simpa only [Rat.cast_one,one_mul] using lpNorm_decreases_exponent_three (by norm_num) hrp (P i)
  have mainPos (i : Fin 3) : 0<signedPair (pairOrbitRow P) localReplay441_model.core.signs i (localReplay441_model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk hA (pairOrbitRow P) fixed.raw i)).trans_le (fixed.main i)
  apply numeric300Mixed391Ordinary76d25To61d20ProjectionSupport16 p hL hU (pairOrbitRow P) chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p (pairOrbitRow P))≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(-10463061899531/10000000000000:ℚ),(1:ℚ),(1:ℚ),(1:ℚ),(-10463061899531/10000000000000:ℚ)]) (0:ℚ))=ordinaryPairProjectionRow (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact ordinaryPairProjectionRow.sound (r:=(5419/2000 : ℝ)) (b:=(61/20 : ℝ))
      (by norm_num) hrp hU ordinary P (fun _ ↦ 1) (10463061899531/10000000000000:ℚ) comparison growth

end HlawkaSchatten.MiddlePrimal
end

open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.MiddlePrimal

theorem solution (p : ℝ) (ha : (3:ℝ) ≤ p) (hb : p ≤ (61/20:ℝ)) (j : Fin 2)
    (ordinary : HasHlawkaConstant (lpNorm (5419/2000:ℝ) : (Fin 3 → ℝ) → ℝ) 1) :
    Lower300Adverse p ((![388,391] : Fin 2 → Fin 409) j) := by
  fin_cases j <;> intro κ P _ state chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed388Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    rcases le_or_gt p (151/50 : ℝ) with hi1 | lo1
    · exact exclude300Mixed388Ordinary301d100To151d50Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (303/100 : ℝ) with hi2 | lo2
    · exact exclude300Mixed388Ordinary151d50To303d100Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi3 | lo3
    · exact exclude300Mixed388Ordinary303d100To76d25Projection lo2.le hi3 ordinary P state.negative chart
    exact exclude300Mixed388Ordinary76d25To61d20Projection lo3.le hb ordinary P state.negative chart
  ·
    rcases le_or_gt p (301/100 : ℝ) with hi0 | lo0
    · exact exclude300Mixed391Ordinary3d1To301d100Projection ha hi0 ordinary P chart
    rcases le_or_gt p (151/50 : ℝ) with hi1 | lo1
    · exact exclude300Mixed391Ordinary301d100To151d50Projection lo0.le hi1 ordinary P state.negative chart
    rcases le_or_gt p (303/100 : ℝ) with hi2 | lo2
    · exact exclude300Mixed391Ordinary151d50To303d100Projection lo1.le hi2 ordinary P state.negative chart
    rcases le_or_gt p (76/25 : ℝ) with hi3 | lo3
    · exact exclude300Mixed391Ordinary303d100To76d25Projection lo2.le hi3 ordinary P state.negative chart
    exact exclude300Mixed391Ordinary76d25To61d20Projection lo3.le hb ordinary P state.negative chart

#print axioms solution

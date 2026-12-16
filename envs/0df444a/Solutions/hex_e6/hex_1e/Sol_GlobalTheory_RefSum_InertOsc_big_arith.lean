-- Prove2me | solution 1 for GlobalTheory.RefSum.InertOsc.big_arith
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T11:16:10.458179+00:00
-- url     : https://prove2.me/submissions/49d17fa8-bd9d-4720-ab73-fb8358bd7994

import Mathlib
import Definitions.hex_27.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ESmall
import Definitions.hex_61.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_StChartF
import Definitions.hex_69.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductDepthSumRoundingOscillationStatement
import Definitions.hex_25.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBetweenZeroAndBoundStatement
import Definitions.hex_03.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorDepthBoundsInertPrimeStatement
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthOscillationLargeInertPrime
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_dc.hex_bf.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SplitQuadraticRamification_not_isBig_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.FGDepth GlobalTheory.CharDepth GlobalTheory.FactorDepth GlobalTheory.RefSum
open GlobalTheory.IndefiniteRowSideFullHecke.TypedPartSplitPrimes (IsIntHom IsOrbit FrobOnType embX primeBelow SplitInK InertInK)
open GlobalTheory.IndefiniteRowSideFullHecke.BigBlockCharacters (HasChars)
open GlobalTheory.IndefiniteRowSideFullHecke.FactorDepthInertBounds (boundAll boundInert boundFine)
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.InertOsc
open GlobalTheory.IndefiniteRowSideFullHecke.SplitQuadraticRamification (IsBig IsSmall IsSpread sumSmallSpread not_isBig_iff)
theorem _root_.solution {i q k m p : ℕ} (hi : i + 1 ≤ k + m) (hk : k ≤ m * p) (hq : q ≤ m) (hp : 2 ≤ p) :
    2 * i + 2 * q * p ≤ 5 * m * p := by
  nlinarith [Nat.mul_le_mul_left m hp, Nat.mul_le_mul_right p hq]

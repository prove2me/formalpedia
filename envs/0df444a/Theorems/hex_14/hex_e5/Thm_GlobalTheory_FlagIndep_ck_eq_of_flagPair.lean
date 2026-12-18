-- Prove2me | Theorems.hex_14.hex_e5.Thm_GlobalTheory_FlagIndep_ck_eq_of_flagPair
-- name    : GlobalTheory.FlagIndep.ck_eq_of_flagPair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T00:32:36.147834+00:00
-- url     : https://prove2.me/theorems/14e54978-2cc7-5cf2-a150-362db7fdd93d
-- title:
--   Flag Indep: ck eq of flag Pair
-- statement:
--   The Flag Indep construction uses the ck eq of flag Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFlagPairIndependent.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CkFlagPairIndependent.lean#L17-L29

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_2c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairsConnectedNormalModelStatement
import Definitions.hex_a7.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairIndependentStatement
import Definitions.hex_45.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernClassFlagPairRankTwoStatement
import Definitions.hex_c7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CkFlagPairIndependent
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.FlagIndep

theorem GlobalTheory.FlagIndep.ck_eq_of_flagPair : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (φ : B.GenIso E E') (r k : ℕ) (P P' : GlobalTheory.Vert.Model.FlagPair φ r) (Q : PicSym B.X), ck (P.toFPair p) k Q = ck (P'.toFPair p) k Q := by sorry

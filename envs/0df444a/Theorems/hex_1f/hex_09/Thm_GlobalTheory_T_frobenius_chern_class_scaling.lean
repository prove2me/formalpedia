-- Prove2me | Theorems.hex_1f.hex_09.Thm_GlobalTheory_T_frobenius_chern_class_scaling
-- name    : GlobalTheory.T.frobenius_chern_class_scaling
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:58:11.532665+00:00
-- url     : https://prove2.me/theorems/1f09fa6e-12cf-545e-8333-c943883ae327
-- title:
--   T: frobenius chern class scaling
-- statement:
--   The T construction uses the frobenius chern class scaling property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusChernClassScalingStatement.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusChernClassScalingStatement.lean#L11-L12

import Mathlib
import Definitions.hex_00.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusChernClassScaling
import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_32.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusChernClassScalingStatement
import Theorems.hex_cb.hex_e4.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_ck

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.frobenius_chern_class_scaling : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (R R' : Pres B) (g : Γ(B.X, ⊤)), IsRootOfP p g p → R.r = 1 → Kills g R.mod → IsFrob p R.mod R'.mod → ∀ k : ℕ, R'.ck p k = ((p : ℚ) ^ k) • R.ck p k := by sorry

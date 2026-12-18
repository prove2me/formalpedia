-- Prove2me | Theorems.hex_0a.hex_c0.Thm_GlobalTheory_Vert_Model_FlagPair_exists_rankTwo_subquotient
-- name    : GlobalTheory.Vert.Model.FlagPair.exists_rankTwo_subquotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:37:18.54538+00:00
-- url     : https://prove2.me/theorems/0ac027ff-93bb-5ac9-8d6a-2de0d4de1101
-- title:
--   Flag Pair: exists rank Two subquotient
-- statement:
--   The Flag Pair construction uses the exists rank Two subquotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairTwoStepExchange.lean#L216-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairTwoStepExchange.lean#L216-L242

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_47.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Adj
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Definitions.hex_f9.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairTwoStepExchange
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GlobalTheory.VB (IsVB IsSubbundle)
open GlobalTheory.CechPic
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option linter.overlappingInstances false

theorem GlobalTheory.Vert.Model.FlagPair.exists_rankTwo_subquotient : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (E E' : B.X.Modules) (φ : B.GenIso E E') (r m : ℕ) (hm : m + 2 ≤ r) (P P' : GlobalTheory.Vert.Model.FlagPair φ r), P.fl.SameStep P'.fl ⟨m, by omega⟩ → P.fl.SameStep P'.fl ⟨m + 2, by omega⟩ → P.fl'.SameStep P'.fl' ⟨m, by omega⟩ → P.fl'.SameStep P'.fl' ⟨m + 2, by omega⟩ → ∃ (W W' : B.X.Modules) (ψ : B.GenIso W W') (R R' : GlobalTheory.Vert.Model.FlagPair ψ 2), ((R.toFPair p).x 0 = (P.toFPair p).x ⟨m, by omega⟩ ∧ (R.toFPair p).x' 0 = (P.toFPair p).x' ⟨m, by omega⟩ ∧ (R.toFPair p).Dv 0 = (P.toFPair p).Dv ⟨m, by omega⟩ ∧ (R.toFPair p).x 1 = (P.toFPair p).x ⟨m + 1, by omega⟩ ∧ (R.toFPair p).x' 1 = (P.toFPair p).x' ⟨m + 1, by omega⟩ ∧ (R.toFPair p).Dv 1 = (P.toFPair p).Dv ⟨m + 1, by omega⟩) ∧ ((R'.toFPair p).x 0 = (P'.toFPair p).x ⟨m, by omega⟩ ∧ (R'.toFPair p).x' 0 = (P'.toFPair p).x' ⟨m, by omega⟩ ∧ (R'.toFPair p).Dv 0 = (P'.toFPair p).Dv ⟨m, by omega⟩ ∧ (R'.toFPair p).x 1 = (P'.toFPair p).x ⟨m + 1, by omega⟩ ∧ (R'.toFPair p).x' 1 = (P'.toFPair p).x' ⟨m + 1, by omega⟩ ∧ (R'.toFPair p).Dv 1 = (P'.toFPair p).Dv ⟨m + 1, by omega⟩) := by sorry

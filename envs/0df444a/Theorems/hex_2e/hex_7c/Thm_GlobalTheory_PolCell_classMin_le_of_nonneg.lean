-- Prove2me | Theorems.hex_2e.hex_7c.Thm_GlobalTheory_PolCell_classMin_le_of_nonneg
-- name    : GlobalTheory.PolCell.classMin_le_of_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:16.772243+00:00
-- url     : https://prove2.me/theorems/2e7c4084-6fda-5285-a964-e65c4724956a
-- title:
--   Pol Cell: class Min le of nonneg
-- statement:
--   The Pol Cell construction uses the class Min le of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntFormDominatingPolFanBaseClassMinMeans.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsIntFormDominatingPolFanBaseClassMinMeans.lean#L88-L90

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdConeStatement
import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStrictIff
import Definitions.hex_74.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DicksonExistsFiniteSubfamilyBelowStatement
import Definitions.hex_c4.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StrictlyConcavePolFanConeRealFormsStatement
import Definitions.hex_b2.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedPsdRationalRadicalConeSubsetIntConeStatement
import Definitions.hex_bb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntFormDominatingPolFanBaseClassMinMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
open GlobalTheory GlobalTheory.PolCell
variable {X : Type} [AddCommGroup X]

theorem GlobalTheory.PolCell.classMin_le_of_nonneg (M : ℕ) {n : ℕ} {B : (Fin n → ℤ) → (Fin n → ℤ) → ℝ} (hB : ∀ x, 0 ≤ B x x)
    {y : Fin n → ZMod (M + 1)} {x : Fin n → ℤ} (hx : redV M x = y) : classMin M B y ≤ B x x := by sorry

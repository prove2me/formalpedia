-- Prove2me | Theorems.hex_09.hex_9a.Thm_GlobalTheory_CovTest_antisym_of_swapEq
-- name    : GlobalTheory.CovTest.antisym_of_swapEq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:27:26.074492+00:00
-- url     : https://prove2.me/theorems/099afe58-b8ee-587a-8580-4e1f922d7ca2
-- title:
--   Cov Test: antisym of swap Eq
-- statement:
--   The Cov Test construction uses the antisym of swap Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowLinAddCompEqZero.lean#L45-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowLinAddCompEqZero.lean#L45-L66

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_85.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymOfEventually
import Definitions.hex_f1.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowLinAddCompEqZero
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.CovTest

theorem GlobalTheory.CovTest.antisym_of_swapEq : ∀ (D : D7) (Y : DV.ShimX D.what₂.Tau) (Φ : ℝ → Fn Y) (hh : Fn Y)
    (G : ℕ → ℤ → ℤ → MvPolynomial (Fin 3) ℝ), LimFam Φ → Propor Y → SwapEq Y G hh (degFl D.what₂.Tau Y.N) →
    (∀ B : ℝ, 2 ≤ B → ∀ R : ℝ, 2 ≤ R → SwapEq Y G (Y.arDeg (GlobalTheory.FlagAr.setB Y B) R) Y.chern) → Antisym Φ hh := by sorry

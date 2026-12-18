-- Prove2me | Theorems.hex_05.hex_51.Thm_GlobalTheory_CovTest_SwapFlProof_lin_update_two_coords
-- name    : GlobalTheory.CovTest.SwapFlProof.lin_update_two_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:18:45.869268+00:00
-- url     : https://prove2.me/theorems/05519c22-fa91-5700-a998-4456b2379980
-- title:
--   Swap Fl Proof: lin update two coords
-- statement:
--   The Swap Fl Proof construction uses the lin update two coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapSymmetricImpliesSwapFlag.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SwapSymmetricImpliesSwapFlag.lean#L27-L40

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_7a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleHermitianMetricGradingStatement
import Definitions.hex_49.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapSymmetricImpliesSwapFlag
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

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
set_option autoImplicit false
open GlobalTheory GlobalTheory.CovTest GlobalTheory.CovTest.SwapFlProof

theorem GlobalTheory.CovTest.SwapFlProof.lin_update_two_coords {κ : Type} [Fintype κ] [DecidableEq κ] (x y : κ) (hxy : x ≠ y) (n n' : κ → ℤ)
    (hx0 : n' x = 0) (hy0 : n' y = 0) (hne : ∀ z, z ≠ x → z ≠ y → n' z = n z) (c₀ c₁ : ℤ) :
    (lin fun z => ∑ j : Fin 3, (![(c₀ : ℝ), c₁, 1] j) *
      ((![Pi.single x 1, Pi.single y 1, n'] : Fin 3 → κ → ℤ) j z : ℝ)) =
      lin fun z => ((Function.update (Function.update n x c₀) y c₁ z : ℤ) : ℝ) := by sorry

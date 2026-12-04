-- Prove2me | Theorems.hex_02.hex_66.Thm_GlobalTheory_CompanionTheory_FormalAlg_exists_iso_of_chart
-- name    : GlobalTheory.CompanionTheory.FormalAlg.exists_iso_of_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:04:53.671005+00:00
-- url     : https://prove2.me/theorems/02667e8c-8edf-548b-859f-e378bc1a361e
-- title:
--   Formal Alg: exists iso of chart
-- statement:
--   The Formal Alg construction uses the exists iso of chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L50-L79

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg

theorem GlobalTheory.CompanionTheory.FormalAlg.exists_iso_of_chart {Y : Scheme.{0}} {A L : LB Y} {τ : Type} (t : τ → A.Sec) (s : τ → L.Sec)
    (c : A.ι → τ) (h1 : ∀ a, (t (c a)).f a = 1) (h2 : ∀ a, A.U a ≤ nonzeroLocus (s (c a)))
    (h3 : ∀ a k j, resG Y (inf_le_left : L.U k ⊓ A.U a ≤ L.U k) ((s j).f k) =
      resG Y inf_le_left ((s (c a)).f k) * resG Y inf_le_right ((t j).f a)) :
    ∃ w : LB.Iso A L, w.IsGen ∧ ∀ j, SecMaps w (t j) (s j) := by sorry

-- Prove2me | Theorems.hex_48.hex_af.Thm_GlobalTheory_CompanionTheory_FormalAlg_resG_app_resG_app
-- name    : GlobalTheory.CompanionTheory.FormalAlg.resG_app_resG_app
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:23:38.964169+00:00
-- url     : https://prove2.me/theorems/48afcb7f-254b-52b8-b8dd-531740e6006f
-- title:
--   Formal Alg: res G app res G app
-- statement:
--   The Formal Alg construction uses the res G app res G app property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L105-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalSectionsCompatibleSystem.lean#L105-L110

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

theorem GlobalTheory.CompanionTheory.FormalAlg.resG_app_resG_app {Y C D : Scheme.{0}} (b : Y ⟶ C) (j : C ⟶ D) {U : D.Opens} {V : C.Opens}
    (hV : V ≤ j ⁻¹ᵁ U) {W' : Y.Opens} (hW' : W' ≤ b ⁻¹ᵁ V) {W : Y.Opens} (hW : W ≤ W')
    (hh : W ≤ (b ≫ j) ⁻¹ᵁ U) (x : Γ(D, U)) :
    resG Y hW (resG Y hW' ((b.app V).hom (resG C hV ((j.app U).hom x)))) = ((b ≫ j).appLE U W hh).hom x := by sorry

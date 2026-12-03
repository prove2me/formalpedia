-- Prove2me | Theorems.hex_1b.hex_9a.Thm_GlobalTheory_CompanionTheory_GrForm_Coc_alt_sum
-- name    : GlobalTheory.CompanionTheory.GrForm.Coc.alt_sum
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:22:04.045158+00:00
-- url     : https://prove2.me/theorems/1b9a508e-cb8c-5175-be75-aec75bcaf25b
-- title:
--   Coc: alt sum
-- statement:
--   The Coc construction uses the alt sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormCocycle.lean#L18-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GradedFormCocycle.lean#L18-L81

import Mathlib
import Definitions.hex_01.hex_2f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_GlobSerreSt
import Definitions.hex_d0.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StCocycle
import Definitions.hex_c0.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DFormMem
import Definitions.hex_e9.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyVanishingAlongIdealFiltration
import Definitions.hex_a1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFormCocycle
import Theorems.hex_85.hex_b4.Thm_GlobalTheory_CompanionTheory_CocProd_tele
import Theorems.hex_dc.hex_25.Thm_GlobalTheory_CompanionTheory_TowerEnd_d_cl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory.CatH (face toLast)
open GlobalTheory.CompanionTheory.CocProd (tele sa_val)
open GlobalTheory.CompanionTheory.TowerEnd (Q dQ val Vals cl d_cl dQ_apply)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GrForm GlobalTheory.CompanionTheory.GrForm.Coc

theorem GlobalTheory.CompanionTheory.GrForm.Coc.alt_sum {B : Type*} [CommRing B] {j : ℕ} (w : Fin j → Fin (j + 2) → B) :
    ∑ i : Fin (j + 2), (-1 : B) ^ (i : ℕ) *
      ∏ k : Fin j, (w k (i.succAbove k.succ) - w k (i.succAbove k.castSucc)) = 0 := by sorry

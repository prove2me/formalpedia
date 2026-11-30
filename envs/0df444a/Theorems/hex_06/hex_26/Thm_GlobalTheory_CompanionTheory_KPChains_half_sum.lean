-- Prove2me | Theorems.hex_06.hex_26.Thm_GlobalTheory_CompanionTheory_KPChains_half_sum
-- name    : GlobalTheory.CompanionTheory.KPChains.half_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:28:20.086827+00:00
-- url     : https://prove2.me/theorems/0626c79b-71cc-57fb-9e7e-30341901a536
-- title:
--   KPChains: half sum
-- statement:
--   The KPChains construction uses the half sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L83-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L83-L93

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_85.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SgMulSelf
import Definitions.hex_db.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BoundarySquareLeviReal
import Theorems.hex_9a.hex_14.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_cp_jacobi
import Theorems.hex_f4.hex_d3.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_d_sq
import Theorems.hex_a1.hex_3e.Thm_GlobalTheory_CompanionTheory_RealMult_BdSqProof_sum_cp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KPChains
open GlobalTheory.CompanionTheory.RealMult (cp Pair2)
open GlobalTheory.CompanionTheory.RealMult.BdSqProof (d_sq cp_jacobi sum_cp)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.KPChains.half_sum {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M] (t : ι → ι → ι → ℂ) (Y : ι → ι → ι → M)
    (hY : ∀ i j k, Y j i k = -Y i j k) :
    (1 / 2 : ℂ) • ∑ i, ∑ j, ∑ k, (t i j k - t j i k) • Y i j k = ∑ i, ∑ j, ∑ k, t i j k • Y i j k := by sorry

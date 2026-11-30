-- Prove2me | Theorems.hex_3c.hex_28.Thm_GlobalTheory_CompanionTheory_KPChains_partB_eq
-- name    : GlobalTheory.CompanionTheory.KPChains.partB_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:27:59.653774+00:00
-- url     : https://prove2.me/theorems/3c28de14-55d2-5d78-968d-a28820d48b37
-- title:
--   KPChains: part B eq
-- statement:
--   The KPChains construction uses the part B eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L112-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BoundarySquareLeviReal.lean#L112-L152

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
variable {R : Type} [Ring R] [Algebra ℂ R]
open Classical

theorem GlobalTheory.CompanionTheory.KPChains.partB_eq {S : Lt n → Prop} (hS : IsClosedL S) (an cr : Lt n → R) (haa : ∀ i j, an i * an j + an j * an i = 0) :
    (1 / 2 : ℂ) • ∑ i : {l // S l}, ∑ j : {l // S l}, ∑ k : {l // S l},
      cstL i.1 j.1 k.1 • (cr k.1 * an j.1 * an i.1) = partB S an cr := by sorry

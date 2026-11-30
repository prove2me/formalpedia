-- Prove2me | Theorems.hex_20.hex_74.Thm_GlobalTheory_CompanionTheory_DegBound_exists_normal_basis
-- name    : GlobalTheory.CompanionTheory.DegBound.exists_normal_basis
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:54:17.216122+00:00
-- url     : https://prove2.me/theorems/20746311-2c71-5c92-9a6a-6922b6c9acbd
-- title:
--   Deg Bound: exists normal basis
-- statement:
--   The Deg Bound construction uses the exists normal basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L11-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DegreeBoundedOfBasis.lean#L11-L59

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound

theorem GlobalTheory.CompanionTheory.DegBound.exists_normal_basis {K : Type} [Field K] {n : ℕ} (W : Submodule K (Fin n → K)) :
    ∃ (k : ℕ) (M : Matrix (Fin n) (Fin k) K) (s : Fin k → Fin n), k ≤ n ∧ M.submatrix s id = 1 ∧
      LinearIndependent K Mᵀ ∧ Submodule.span K (Set.range Mᵀ) = W := by sorry

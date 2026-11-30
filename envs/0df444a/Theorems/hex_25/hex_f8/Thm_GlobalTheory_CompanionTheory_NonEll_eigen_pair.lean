-- Prove2me | Theorems.hex_25.hex_f8.Thm_GlobalTheory_CompanionTheory_NonEll_eigen_pair
-- name    : GlobalTheory.CompanionTheory.NonEll.eigen_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:36:41.607702+00:00
-- url     : https://prove2.me/theorems/25f81604-353a-505e-b7a3-1f3aea018a8e
-- title:
--   Non Ell: eigen pair
-- statement:
--   The Non Ell construction uses the eigen pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean#L88-L95

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.NonEll.eigen_pair (D : GL (Fin n) ℂ) {μ ν : ℂ} {x y : Fin n → ℂ} (hx : x ∈ (endN D).eigenspace μ)
    (hy : y ∈ (endN D).eigenspace ν) (h : conj μ * ν ≠ 1) : formB D x y = 0 := by sorry

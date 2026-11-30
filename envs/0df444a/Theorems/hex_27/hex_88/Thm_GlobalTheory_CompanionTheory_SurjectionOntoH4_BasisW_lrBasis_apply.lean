-- Prove2me | Theorems.hex_27.hex_88.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_BasisW_lrBasis_apply
-- name    : GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW.lrBasis_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:57:21.172148+00:00
-- url     : https://prove2.me/theorems/27884535-0c23-503e-9adf-f9f18eac0538
-- title:
--   Basis W: lr Basis apply
-- statement:
--   The Basis W construction uses the lr Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormsBasis.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MonomialFormsBasis.lean#L18-L20

import Mathlib
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_72.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonLNegOneEMul
import Definitions.hex_d2.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialFormsBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SurjectionOntoH4 GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW
open CrystallineSemistableComparison.Onto GlobalTheory.CompanionTheory.SurjectionOntoH4
variable {K : Type} [Field K] {n d : ℕ}

theorem GlobalTheory.CompanionTheory.SurjectionOntoH4.BasisW.lrBasis_apply (g : Gam n d) : lrBasis (K := K) g = monL K g := by sorry

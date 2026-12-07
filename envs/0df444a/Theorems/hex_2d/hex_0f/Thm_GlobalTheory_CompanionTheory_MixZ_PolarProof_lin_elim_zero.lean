-- Prove2me | Theorems.hex_2d.hex_0f.Thm_GlobalTheory_CompanionTheory_MixZ_PolarProof_lin_elim_zero
-- name    : GlobalTheory.CompanionTheory.MixZ.PolarProof.lin_elim_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:18:28.041998+00:00
-- url     : https://prove2.me/theorems/2d0f322c-208a-54cd-9f78-9aea400af281
-- title:
--   Polar Proof: lin elim zero
-- statement:
--   The Polar Proof construction uses the lin elim zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L156-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MixedPolarizationIdentity.lean#L156-L158

import Mathlib
import Definitions.hex_fa.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothHermCombLine
import Definitions.hex_a0.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MixedPolarizationIdentity
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.ArInt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MixZ GlobalTheory.CompanionTheory.MixZ.PolarProof
variable {κ : Type} [Fintype κ]

theorem GlobalTheory.CompanionTheory.MixZ.PolarProof.lin_elim_zero (n : κ → ℤ) :
    lin (fun o : Option κ => (((o.elim 0 n : ℤ)) : ℝ)) = rename some (lin fun i => (n i : ℝ)) := by sorry

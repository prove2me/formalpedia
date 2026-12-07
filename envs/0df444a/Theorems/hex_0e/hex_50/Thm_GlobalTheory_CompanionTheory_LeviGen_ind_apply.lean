-- Prove2me | Theorems.hex_0e.hex_50.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_apply
-- name    : GlobalTheory.CompanionTheory.LeviGen.ind_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:19:53.252178+00:00
-- url     : https://prove2.me/theorems/0e508fe8-6f73-5769-9004-2e267dfc1985
-- title:
--   Levi Gen: ind apply
-- statement:
--   The Levi Gen construction uses the ind apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L317-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsUnitOfComm.lean#L317-L318

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open Matrix
open Formalism.UG (cT)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
variable {A : Type} [CommRing A] {r : ℕ}

theorem GlobalTheory.CompanionTheory.LeviGen.ind_apply (I : Set (Fin r)) (i : Fin r) [Decidable (i ∈ I)] : (ind I i : A) = if i ∈ I then 1 else 0 := by sorry

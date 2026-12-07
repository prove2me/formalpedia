-- Prove2me | Theorems.hex_20.hex_60.Thm_GlobalTheory_CompanionTheory_LeviGen_sum_ind_block
-- name    : GlobalTheory.CompanionTheory.LeviGen.sum_ind_block
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:00:43.148071+00:00
-- url     : https://prove2.me/theorems/20609077-5670-55cd-8514-698e81ab48af
-- title:
--   Levi Gen: sum ind block
-- statement:
--   The Levi Gen construction uses the sum ind block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L39-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L39-L67

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart

theorem GlobalTheory.CompanionTheory.LeviGen.sum_ind_block {A : Type} [CommRing A] {r : ℕ} (T : Finset (Fin r)) :
    ∑ k ∈ T, (ind (block T k) : Fin r → A) = ind (upTo T) := by sorry

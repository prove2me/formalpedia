-- Prove2me | Theorems.hex_41.hex_14.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_upTo_insert
-- name    : GlobalTheory.CompanionTheory.LeviGen.ind_upTo_insert
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:01:32.42421+00:00
-- url     : https://prove2.me/theorems/411452f6-b875-585c-9419-cdfa62fc5c1b
-- title:
--   Levi Gen: ind up To insert
-- statement:
--   The Levi Gen construction uses the ind up To insert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L23-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AdelicHaarFiniteInfiniteProduct.lean#L23-L37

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

theorem GlobalTheory.CompanionTheory.LeviGen.ind_upTo_insert {A : Type} [CommRing A] {r : ℕ} (S : Finset (Fin r)) (a : Fin r) :
    (ind (upTo (insert a S)) : Fin r → A) = ind {i | i ≤ a} + ind (upTo S) - ind {i | i ≤ a} * ind (upTo S) := by sorry

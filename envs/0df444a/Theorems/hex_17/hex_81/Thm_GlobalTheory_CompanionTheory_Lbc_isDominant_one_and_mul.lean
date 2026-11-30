-- Prove2me | Theorems.hex_17.hex_81.Thm_GlobalTheory_CompanionTheory_Lbc_isDominant_one_and_mul
-- name    : GlobalTheory.CompanionTheory.Lbc.isDominant_one_and_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:37:21.09313+00:00
-- url     : https://prove2.me/theorems/17818305-d1f7-5641-b107-8e6ffbb6b120
-- title:
--   Lbc: is Dominant one and mul
-- statement:
--   The Lbc construction uses the is Dominant one and mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDominantOneAndMul.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsDominantOneAndMul.lean#L8-L33

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_2b.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsDominantOneAndMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lbc

theorem GlobalTheory.CompanionTheory.Lbc.isDominant_one_and_mul :
    ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
      (N : ℕ) (J : Subgroup (GL (Fin N) k)) (h : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N),
      IsDominant k N J d hd 1 ∧ ∀ t t' : Levi k (Bl d), IsDominant k N J d hd t →
        IsDominant k N J d hd t' → IsDominant k N J d hd (t * t') := by sorry

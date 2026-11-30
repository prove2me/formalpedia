-- Prove2me | Theorems.hex_0e.hex_58.Thm_GlobalTheory_CompanionTheory_LevChainRel_key_id
-- name    : GlobalTheory.CompanionTheory.LevChainRel.key_id
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:55:17.339276+00:00
-- url     : https://prove2.me/theorems/0e58e2b4-2310-5de7-a4a7-ec05bd301c43
-- title:
--   Lev Chain Rel: key id
-- statement:
--   The Lev Chain Rel construction uses the key id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L179-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviRelationsReal.lean#L179-L191

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_25.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviRelationsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.LvChain
open Formalism.REAL (GlRel)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LevChainRel
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.LevChainRel.key_id (s t u : Bool) (a b c d x y : Fin n) (k : Lt n) :
    ((if d = x then adG s a b (xor t u) c y k else 0) - (if y = c then adG s a b (xor t u) x d k else 0)) -
      ((if b = x then adG t c d (xor s u) a y k else 0) - (if y = a then adG t c d (xor s u) x b k else 0)) =
    (if b = c then adG (xor s t) a d u x y k else 0) - (if d = a then adG (xor s t) c b u x y k else 0) := by sorry

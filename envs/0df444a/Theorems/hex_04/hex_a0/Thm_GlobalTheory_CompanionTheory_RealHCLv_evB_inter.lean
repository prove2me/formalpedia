-- Prove2me | Theorems.hex_04.hex_a0.Thm_GlobalTheory_CompanionTheory_RealHCLv_evB_inter
-- name    : GlobalTheory.CompanionTheory.RealHCLv.evB_inter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:17:52.584695+00:00
-- url     : https://prove2.me/theorems/04a02fe4-f9c0-5425-b7a4-1c9d6b59c176
-- title:
--   Real HCLv: ev B inter
-- statement:
--   The Real HCLv construction uses the ev B inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L198-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarishChandraDecompositionLevi.lean#L198-L212

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
import Definitions.hex_a2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdFamL
import Definitions.hex_cb.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarishChandraDecompositionLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealHCLv
open PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealHCLv.evB_inter {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (lev : Fin n → ℕ)
    (X1 X2 : Fin n → Fin n → Module.End ℂ V) (Y1 Y2 : Fin n → Fin n → Module.End ℂ V') (f : V →ₗ[ℂ] V')
    (h1 : ∀ p q, lev p = lev q → ∀ v, f (X1 p q v) = Y1 p q (f v))
    (h2 : ∀ p q, lev p = lev q → ∀ v, f (X2 p q v) = Y2 p q (f v)) (b : FA n) (v : V) :
    f (GlobalTheory.CompanionTheory.PairMult.evB lev X1 X2 b v) = GlobalTheory.CompanionTheory.PairMult.evB lev Y1 Y2 b (f v) := by sorry

-- Prove2me | Theorems.hex_3f.hex_9c.Thm_GlobalTheory_CompanionTheory_InjRL_gl_diag
-- name    : GlobalTheory.CompanionTheory.InjRL.gl_diag
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:12:10.637723+00:00
-- url     : https://prove2.me/theorems/3f9c89a5-8252-5892-891b-221065340c00
-- title:
--   Inj RL: gl diag
-- statement:
--   The Inj RL construction uses the gl diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L250-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InjectiveRestrictionOfBdsqVanish.lean#L250-L264

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_98.hex_2b.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_WtProj
import Definitions.hex_31.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveRestrictionOfBdsqVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InjRL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]

theorem GlobalTheory.CompanionTheory.InjRL.gl_diag {F : Fin n → Fin n → Module.End ℂ V} (h : Formalism.REAL.GlRel F) {a b : Fin n} (hab : a ≠ b) (c : Fin n)
    (x : V) : F c c (F a b x) = F a b (F c c x) +
      ((((if a = c then 1 else 0) - (if b = c then 1 else 0) : ℝ)) : ℂ) • F a b x := by sorry

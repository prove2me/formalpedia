-- Prove2me | Theorems.hex_21.hex_bb.Thm_GlobalTheory_CompanionTheory_WhitDict_whitChar_eq_psiN
-- name    : GlobalTheory.CompanionTheory.WhitDict.whitChar_eq_psiN
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:27:03.7965+00:00
-- url     : https://prove2.me/theorems/21bbe55f-7347-5600-a57d-fdab07ab6ae0
-- title:
--   Whit Dict: whit Char eq psi N
-- statement:
--   The Whit Dict construction uses the whit Char eq psi N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumFilterSuperdiag.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SumFilterSuperdiag.lean#L13-L17

import Mathlib
import Definitions.hex_91.hex_f9.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_CuspGenericWhittaker_CuspGeneric
import Definitions.hex_62.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumFilterSuperdiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Whit
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitDict

theorem GlobalTheory.CompanionTheory.WhitDict.whitChar_eq_psiN : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ψ : AddChar k Circle) (n : ℕ) (u : unipB k (Fin n)), ((whitChar ψ n u : ℂˣ) : ℂ) = GroundTheory.Automorphic.Whittaker.psiN (Circle.coeHom.compAddChar ψ) (u : GL (Fin n) k) := by sorry

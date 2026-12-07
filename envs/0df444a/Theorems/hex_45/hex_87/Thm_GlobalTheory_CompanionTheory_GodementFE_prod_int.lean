-- Prove2me | Theorems.hex_45.hex_87.Thm_GlobalTheory_CompanionTheory_GodementFE_prod_int
-- name    : GlobalTheory.CompanionTheory.GodementFE.prod_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:05.812026+00:00
-- url     : https://prove2.me/theorems/4587f898-b210-50e8-ac72-67f2b2cd8d2e
-- title:
--   Godement FE: prod int
-- statement:
--   The Godement FE construction uses the prod int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L123-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L123-L140

import Mathlib
import Definitions.hex_c1.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_FunctionalEquationGL2GL1Complex
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_6a.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set
open Ad3.K Ad3.K.LC Ad3.K.LC.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementFE

theorem GlobalTheory.CompanionTheory.GodementFE.prod_int (G : ℂ → ℂ → ℂ) (hG : Measurable fun p : ℂ × ℂ => G p.1 p.2) (C : ℝ)
    (hb : ∀ x ξ, ‖G x ξ‖ ≤ C * (dd x * dd ξ)) (p q : ℤ) (s s' : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) (h0' : 0 < s'.re) (h1' : s'.re < 1) :
    Integrable (fun z : ℂˣ × ℂˣ => G z.1 z.2 * chC p s z.1 * chC q s' z.2) (mulC.prod mulC) := by sorry

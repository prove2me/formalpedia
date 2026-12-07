-- Prove2me | Theorems.hex_43.hex_97.Thm_GlobalTheory_CompanionTheory_GodementFE_tate_slice
-- name    : GlobalTheory.CompanionTheory.GodementFE.tate_slice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:38.121519+00:00
-- url     : https://prove2.me/theorems/4397dc89-3e61-54ed-8baf-afe893e38c86
-- title:
--   Godement FE: tate slice
-- statement:
--   The Godement FE construction uses the tate slice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L216-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementFunctionalEquation.lean#L216-L275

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

theorem GlobalTheory.CompanionTheory.GodementFE.tate_slice (hT : TateFunctionalEquationComplex) (f : SchwartzMap (Fin 2 → ℂ) ℂ) (x : ℂ) (m : ℤ) (s : ℂ)
    (h0 : 0 < s.re) (h1 : s.re < 1) :
    ∫ ξ : ℂˣ, sF f x ξ * chC m s ξ ∂mulC =
      (1 / 2) * (-1) ^ m * gC (-m) (1 - s) * ∫ u : ℂˣ, f ![x, u] * chC (-m) (1 - s) u ∂mulC := by sorry

-- Prove2me | Theorems.hex_0a.hex_e1.Thm_GlobalTheory_CompanionTheory_FrameCasimir_alg_sq
-- name    : GlobalTheory.CompanionTheory.FrameCasimir.alg_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:36:40.134379+00:00
-- url     : https://prove2.me/theorems/0ae152c1-6f39-5253-a410-127b5816c038
-- title:
--   Frame Casimir: alg sq
-- statement:
--   The Frame Casimir construction uses the alg sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L66-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapSingleAtEmb.lean#L66-L71

import Mathlib
import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_da.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapSingleAtEmb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL PositivityTheory.Rg.Cz
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrameCasimir

theorem GlobalTheory.CompanionTheory.FrameCasimir.alg_sq {R : Type} [Ring R] [Algebra ℂ R] (u w : R) :
    (u + w) * (u + w) - (Complex.I • u - Complex.I • w) * (Complex.I • u - Complex.I • w) =
      (2 : ℂ) • (u * u) + (2 : ℂ) • (w * w) := by sorry

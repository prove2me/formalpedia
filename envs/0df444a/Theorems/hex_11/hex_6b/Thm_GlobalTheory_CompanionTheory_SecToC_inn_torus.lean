-- Prove2me | Theorems.hex_11.hex_6b.Thm_GlobalTheory_CompanionTheory_SecToC_inn_torus
-- name    : GlobalTheory.CompanionTheory.SecToC.inn_torus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:06:15.649128+00:00
-- url     : https://prove2.me/theorems/116b8593-67ca-551b-8eae-cb3ccaccd234
-- title:
--   Sec To C: inn torus
-- statement:
--   The Sec To C construction uses the inn torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L80-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SecondIntegralOfFubini.lean#L80-L142

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_b0.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegralOfFubini
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecToC
open Ad3.K.LC Ad3.K.LC.B

theorem GlobalTheory.CompanionTheory.SecToC.inn_torus : ∀ (Ψ : Ad3.K.LC.Sw) (a b : ℂˣ) (o : GL (Fin 3) ℂ) (h : Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ),
    Ad3.K.LC.inn Ψ (Ad3.dg (a * b) b 1 * o) h t =
      ((‖(a : ℂ)‖ ^ 4 * ‖(b : ℂ)‖ ^ 4 : ℝ) : ℂ) *
        Ad3.K.LC.B.innB (Ad3.K.LC.B.rt o (Ψ : Ad3.K.LC.B.E5 → ℂ))
          (Matrix.of.symm (h * Matrix.diagonal ![(a : ℂ) * b, (b : ℂ)])) ((a : ℂ) * b * t) a b := by sorry

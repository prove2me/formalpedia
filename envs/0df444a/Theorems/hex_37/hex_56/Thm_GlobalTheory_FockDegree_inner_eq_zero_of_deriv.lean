-- Prove2me | Theorems.hex_37.hex_56.Thm_GlobalTheory_FockDegree_inner_eq_zero_of_deriv
-- name    : GlobalTheory.FockDegree.inner_eq_zero_of_deriv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:26:09.983478+00:00
-- url     : https://prove2.me/theorems/375617d0-7a13-59d3-9d5c-a58940f6915a
-- title:
--   Fock Degree: inner eq zero of deriv
-- statement:
--   The Fock Degree construction uses the inner eq zero of deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L10-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FockKsetPreservesHomogeneousDegree.lean#L10-L41

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_fc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockKsetPreservesHomogeneousDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDegree
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg

theorem GlobalTheory.FockDegree.inner_eq_zero_of_deriv {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : ℝ → H →L[ℂ] H) (hn : ∀ t x, ‖U t x‖ = ‖x‖) (hinv : ∀ t x, U t (U (-t) x) = x)
    (K : H →L[ℂ] H) (hK : ∀ t x, K (U t x) = U t (K x)) (x v : H) (a b : ℝ) (hab : a ≠ b)
    (hx : HasDerivAt (fun t : ℝ => U t x) ((Complex.I * a) • x) 0)
    (hv : HasDerivAt (fun t : ℝ => U t v) ((Complex.I * b) • v) 0) :
    inner ℂ x (K v) = 0 := by sorry

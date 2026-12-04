-- Prove2me | Theorems.hex_3b.hex_b4.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_LagrangeInterpolation_lagrangePoly_eval_eq_one
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.lagrangePoly_eval_eq_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:45:53.780668+00:00
-- url     : https://prove2.me/theorems/3bb4a180-0d5a-5eb0-a9b4-fd2c4c38f5ce
-- title:
--   Lagrange Interpolation: lagrange Poly eval eq one
-- statement:
--   The Lagrange Interpolation construction uses the lagrange Poly eval eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoLagrange.lean#L35-L41

import Definitions.hex_c3.hex_99.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoEigOrth
import Definitions.hex_aa.hex_25.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoLagrange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
open Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.LagrangeInterpolation.lagrangePoly_eval_eq_one {ι κ : Type*} (c : ι → ℂ) (d : κ → ℂ) (bad : ι → Finset κ) {ρ : ι} {σ : κ}
    (h : d σ = c ρ) (hne : ∀ τ ∈ bad ρ, d τ ≠ c ρ) : (lagP c d bad ρ).eval (d σ) = 1 := by sorry

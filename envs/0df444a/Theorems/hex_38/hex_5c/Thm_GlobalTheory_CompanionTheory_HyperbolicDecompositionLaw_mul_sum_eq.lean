-- Prove2me | Theorems.hex_38.hex_5c.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_mul_sum_eq
-- name    : GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.mul_sum_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:53:23.344756+00:00
-- url     : https://prove2.me/theorems/385c698e-6cb4-5471-a50c-b3f37d18770b
-- title:
--   Hyperbolic Decomposition Law: mul sum eq
-- statement:
--   The Hyperbolic Decomposition Law construction uses the mul sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L98-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L98-L103

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
variable {R : Type} [CommRing R] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.mul_sum_eq {t : ℕ} {X : Matrix (Fin n) (Fin n) R} {P : Matrix (Fin n) (Fin t) R} {g : Matrix (Fin t) (Fin t) R}
    {Q : Matrix (Fin n) (Fin b) R} {J : Matrix (Fin t) (Fin a) R} {J₀ : Matrix (Fin t) (Fin b) R}
    {y : Matrix (Fin a) (Fin b) R} {z : Matrix (Fin b) (Fin b) R} (e1 : X * P = P * g) (e2 : X * Q = Q * z)
    (h0 : g * J₀ = J * y + J₀ * z) : X * (P * J₀ + Q) = P * J * y + (P * J₀ + Q) * z := by sorry

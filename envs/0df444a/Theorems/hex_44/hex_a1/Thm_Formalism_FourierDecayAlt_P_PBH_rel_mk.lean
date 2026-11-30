-- Prove2me | Theorems.hex_44.hex_a1.Thm_Formalism_FourierDecayAlt_P_PBH_rel_mk
-- name    : Formalism.FourierDecayAlt.P.PBH.rel_mk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:29:15.933591+00:00
-- url     : https://prove2.me/theorems/44a1d0b9-f81e-53bf-ae66-126131068737
-- title:
--   PBH: rel mk
-- statement:
--   The PBH construction uses the rel mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L34-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/MrelConjTranspose.lean#L34-L38

import Definitions.hex_9f.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftVectorZeroBlock
import Definitions.hex_3b.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MrelConjTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k ρ : ℕ}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
variable {T : V →ₗ[ℂ] V'}

theorem Formalism.FourierDecayAlt.P.PBH.rel_mk {X : Module.End ℂ V} {Xs : Module.End ℂ V} {X' Xs' : Module.End ℂ V'}
    (h1 : ∀ v, X' (T v) = T (X v)) (h2 : ∀ v, Xs' (T v) = T (Xs v)) : Rel T (mkP X Xs) (mkP X' Xs') := by sorry

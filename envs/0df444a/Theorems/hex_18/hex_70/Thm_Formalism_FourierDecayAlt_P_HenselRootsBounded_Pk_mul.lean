-- Prove2me | Theorems.hex_18.hex_70.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_Pk_mul
-- name    : Formalism.FourierDecayAlt.P.HenselRootsBounded.Pk_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-22T19:39:13.546551+00:00
-- url     : https://prove2.me/theorems/1870c7c2-c6ad-4292-889b-b8afce64bee5
-- title:
--   Hensel Roots Bounded: Pk mul
-- statement:
--   The Hensel Roots Bounded construction uses the Pk mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HenselRootsBounded.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/HenselRootsBounded.lean#L32-L38

import Definitions.hex_ae.hex_a9.Def_Formalism_HermitianCurvature_ThetaExistenceInductiveFromPieces
import Definitions.hex_53.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HenselRootsBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.FourierDecayAlt.A5 Formalism.FourierDecayAlt.A6 Filter Topology
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.HenselRootsBounded
variable {K : Type} [CommRing K] {R : Subring K} {ϖ : Kˣ}

theorem Formalism.FourierDecayAlt.P.HenselRootsBounded.Pk_mul {k l : ℤ} {x y : K} (hx : x ∈ Pk R ϖ k) (hy : y ∈ Pk R ϖ l) :
    x * y ∈ Pk R ϖ (k + l) := by sorry

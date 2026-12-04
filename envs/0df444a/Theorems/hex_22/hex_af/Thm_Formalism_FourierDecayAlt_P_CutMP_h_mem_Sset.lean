-- Prove2me | Theorems.hex_22.hex_af.Thm_Formalism_FourierDecayAlt_P_CutMP_h_mem_Sset
-- name    : Formalism.FourierDecayAlt.P.CutMP.h_mem_Sset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:47:30.493347+00:00
-- url     : https://prove2.me/theorems/22af5a19-7076-5343-8b53-df739939db60
-- title:
--   Cut MP: h mem Sset
-- statement:
--   The Cut MP construction uses the h mem Sset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutRegFF.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutRegFF.lean#L89-L90

import Definitions.hex_5b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutMP2
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_b7.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutMP.h_mem_Sset (z : Fin (2 * r + k + 1) → ℂ) {h : Q.Mx k r} (hh : h ∈ UWset k r z) : h ∈ Sset k r z := by sorry

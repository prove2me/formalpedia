-- Prove2me | Theorems.hex_10.hex_e2.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_leftFactor_continuousOn
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.leftFactor_continuousOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:54:39.353474+00:00
-- url     : https://prove2.me/theorems/10e210ce-1785-5d9f-b0b3-573e612fc944
-- title:
--   Partial Bessel Properness: left Factor continuous On
-- statement:
--   The Partial Bessel Properness construction uses the left Factor continuous On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L71-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L71-L85

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PartialBesselProperness
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k p ρ n : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.leftFactor_continuousOn (Bj : B.RealPlaceData k ρ Wp Wq) :
    ContinuousOn (fun x : PBQ.XP k p ρ => PBQ.sP Bj x) {x | PBQ.GoodP Bj x} := by sorry

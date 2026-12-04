-- Prove2me | Theorems.hex_2d.hex_56.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_ckOn_gI
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.ckOn_gI
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:56:35.132309+00:00
-- url     : https://prove2.me/theorems/2d561c53-5399-55ec-ab36-11bf8e411b8f
-- title:
--   Partial Bessel Properness: ck On g I
-- statement:
--   The Partial Bessel Properness construction uses the ck On g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L183-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L183-L192

import Definitions.hex_44.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbWords
import Definitions.hex_4a.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftFubiniNormalizedTower
import Definitions.hex_af.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVZeroOfVanish
import Theorems.hex_79.hex_47.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B4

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
open Formalism.FourierDecayAlt.P.B4 Formalism.FourierDecayAlt.P.ChartIntegralLocal Formalism.FourierDecayAlt.P.SmoothnessOnGoodSet

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.ckOn_gI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {m : ℕ∞} {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn m (GV k n) Ψ) (x : PBQ.XP k p ρ) : CkOn m (GV k n) (gI Bj e Ψ x) := by sorry

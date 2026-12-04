-- Prove2me | Theorems.hex_34.hex_dd.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_gI_top
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.gI_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:55:14.023146+00:00
-- url     : https://prove2.me/theorems/34ddd594-5c82-5802-a1a0-20ee84027734
-- title:
--   Partial Bessel Properness: g I top
-- statement:
--   The Partial Bessel Properness construction uses the g I top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L312-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L312-L320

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
open Formalism.FourierDecayAlt.P.CapelliWordSumExpansion

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.gI_top (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) (Ψ : B.Mat k n → (Wq →L[ℂ] Wp)) (u : ℂ)
    (a b : Fin (2 * n + k + 1)) (x : PBQ.XP k p ρ) (g : B.Mat k n) :
    gI Bj e (Top (Q.EH k n) u a b Ψ) x g =
      (if a = b then u • gI Bj e Ψ x g else 0) +
        (gI Bj e (RdV (Xa k n a b) Ψ) x g + Complex.I • gI Bj e (RdV (Xb k n a b) Ψ) x g) := by sorry

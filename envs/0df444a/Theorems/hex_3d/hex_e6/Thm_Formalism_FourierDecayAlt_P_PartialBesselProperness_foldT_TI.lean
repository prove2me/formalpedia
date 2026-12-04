-- Prove2me | Theorems.hex_3d.hex_e6.Thm_Formalism_FourierDecayAlt_P_PartialBesselProperness_foldT_TI
-- name    : Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_TI
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:54:27.028479+00:00
-- url     : https://prove2.me/theorems/3de6fe80-b6b7-5f4d-9674-4d0fe825fc84
-- title:
--   Partial Bessel Properness: fold T TI
-- statement:
--   The Partial Bessel Properness construction uses the fold T TI property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L386-L421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RdVZeroOfVanish.lean#L386-L421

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
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.PartialBesselProperness.foldT_TI (Bj : B.RealPlaceData k ρ Wp Wq) (e : p + ρ = n) {Ψ : B.Mat k n → (Wq →L[ℂ] Wp)}
    (hΨ : CkOn ⊤ (GV k n) Ψ) {U : Set (B.Mat k n)} (hU : IsOpen U) (hv : VanishL Bj e Ψ U) :
    ∀ ts : List (ℂ × Fin (2 * n + k + 1) × Fin (2 * n + k + 1)),
      CkOn ⊤ (GV k n) (foldT ts Ψ) ∧ VanishL Bj e (foldT ts Ψ) U ∧
        ∀ y ∈ U, y ∈ GV k n → foldT ts (TI Bj e Ψ) y = TI Bj e (foldT ts Ψ) y
  := by sorry

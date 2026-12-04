-- Prove2me | Theorems.hex_34.hex_8f.Thm_Formalism_FourierDecayAlt_P_CutSHD_jf_hasDerivAt
-- name    : Formalism.FourierDecayAlt.P.CutSHD.jf_hasDerivAt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:27:49.828498+00:00
-- url     : https://prove2.me/theorems/348fe994-c170-52ed-96a6-62e6a993e3a9
-- title:
--   Cut SHD: jf has Deriv At
-- statement:
--   The Cut SHD construction uses the jf has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L99-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHFamJFDeriv.lean#L99-L183

import Definitions.hex_66.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSH2
import Definitions.hex_d2.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFOK
import Definitions.hex_2c.hex_f6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamDeriv
import Definitions.hex_4f.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHCellTie
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_f4.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaConjOfParts
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_98.hex_11.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNConjTranspose
import Definitions.hex_ff.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHFamJFDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSHD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.CutSH
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSHD.jf_hasDerivAt (D : B.RealPlaceData k r Wp Wq) (G G' : ℂ → B.Mat k r → (Wq →L[ℂ] Wp)) (t v : ℂ) {δ : ℝ}
    (hδ : 0 < δ) {γ₀ : B.Mat k r} (hγ : γ₀ ∈ JF.Om k r D.z D.z')
    (hGcc : ∀ u ∈ Metric.closedBall t δ, ∀ A : ℝ, B.InCC A 0 (G u))
    (hG'cc : ∀ A : ℝ, B.InCC A 0 (G' t))
    (hd : ∀ γ ∈ B.GV k r, ∀ u ∈ Metric.closedBall t δ, ∃ L : ℂ →L[ℝ] (Wq →L[ℂ] Wp),
      HasFDerivAt (fun w => G w γ) L u ∧ L v = G' u γ)
    (Φ : B.Mat k r → (Wq →L[ℂ] Wp)) (hΦcc : ∀ A : ℝ, B.InCC A 0 Φ) (c : ℝ)
    (hdom : ∀ u ∈ Metric.closedBall t δ, ∀ p, D.inSS p → ‖B.rho D p (G' u) γ₀‖ ≤ c * ‖B.rho D p Φ γ₀‖) :
    HasDerivAt (fun s : ℝ => B.JF D (G (t + (s : ℂ) * v)) γ₀) (B.JF D (G' t) γ₀) 0 := by sorry

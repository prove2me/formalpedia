-- Prove2me | Theorems.hex_47.hex_56.Thm_Formalism_FourierDecayAlt_P_CutSE_beta_lin_rdQ
-- name    : Formalism.FourierDecayAlt.P.CutSE.beta_lin_rdQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:48:17.238775+00:00
-- url     : https://prove2.me/theorems/4756af9e-d7cf-538e-857d-e17d336d9412
-- title:
--   Cut SE: beta lin rd Q
-- statement:
--   The Cut SE construction uses the beta lin rd Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfQuadratic.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadialIdentityOfQuadratic.lean#L36-L50

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq] [FiniteDimensional ℂ Wp]

theorem Formalism.FourierDecayAlt.P.CutSE.beta_lin_rdQ (D : B.RealPlaceData k r Wp Wq) (s : ℂ) (F0 F1 F2 F' : B.Mat k r → (Wq →L[ℂ] Wp))
    (h1 : ∀ (A : ℝ) (m : ℕ), B.InCC A m F1) (h2 : ∀ (A : ℝ) (m : ℕ), B.InCC A m F2)
    (h' : ∀ (A : ℝ) (m : ℕ), B.InCC A m F')
    (h : ∀ q ∈ JF.QDom k r D.z D.z', s • B.JF D F0 (B.gq D q) = B.JF D F1 (B.gq D q) - B.JF D F2 (B.gq D q)) :
    s * B.beta D F0 F' = B.beta D F1 F' - B.beta D F2 F' := by sorry

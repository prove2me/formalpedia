-- Prove2me | Theorems.hex_03.hex_57.Thm_P2M_Formalism_FourierDecayAlt_P_CutSE_nice_min__62473321ecf0
-- name    : P2M_Formalism_FourierDecayAlt_P_CutSE_nice_min__62473321ecf0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:46:17.115625+00:00
-- url     : https://prove2.me/theorems/03574db2-43dd-5b52-9713-0fbe4f57c429
-- title:
--   P2 M Formalism Fourier Decay Alt P Cut SE nice min  62473321ecf0: P2 M Formalism Fourier Decay Alt P Cut SE nice min  62473321ecf0
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Cut SE nice min  62473321ecf0 construction uses the P2 M Formalism Fourier Decay Alt P Cut SE nice min  62473321ecf0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L141-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L141-L143

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_CutSE_nice_min__62473321ecf0 {k r : ℕ} {Bs : B.RealPlaceData k r Wp Wq} {ε ε' : ℝ} {G : Mx k r → (Wq →L[ℂ] Wp)}
    (h : JC.NiceCoef Bs ε' G) : JC.NiceCoef Bs (min ε ε') G := by sorry

alias «Formalism».«FourierDecayAlt».«P».«CutSE».«nice_min'» := P2M_Formalism_FourierDecayAlt_P_CutSE_nice_min__62473321ecf0

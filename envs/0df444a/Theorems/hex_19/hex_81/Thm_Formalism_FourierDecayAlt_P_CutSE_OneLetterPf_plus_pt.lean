-- Prove2me | Theorems.hex_19.hex_81.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_plus_pt
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.plus_pt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:17:39.01281+00:00
-- url     : https://prove2.me/theorems/198127b9-a81f-5494-8260-d18fb88d800e
-- title:
--   One Letter Pf: plus pt
-- statement:
--   The One Letter Pf construction uses the plus pt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L52-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L52-L61

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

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
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
open Formalism.FourierDecayAlt.P.CutSE.OneLetterPf
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.plus_pt (t Y : ℂ) (ht : t ≠ 0) (hY : conj Y = Y) (A0 A1 B0 B1 SubquotientNontrivial ProjectiveBundleFormulaTorsion : Wq →L[ℂ] Wp) :
    B.hsInner (-((conj t)⁻¹ • A1)) (Y • B0 + ProjectiveBundleFormulaTorsion - t • B1) +
      B.hsInner (conj t • A0 + (Y + 1) • A1 - SubquotientNontrivial) (t⁻¹ • B0) =
    (B.hsInner A0 B0 + B.hsInner A1 B1) + (conj t)⁻¹ * B.hsInner A1 B0 -
      B.hsInner ((conj t)⁻¹ • SubquotientNontrivial) B0 - B.hsInner A1 (t⁻¹ • ProjectiveBundleFormulaTorsion) := by sorry

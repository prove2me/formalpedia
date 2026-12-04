-- Prove2me | Theorems.hex_2b.hex_a3.Thm_Formalism_FourierDecayAlt_P_CutSE_OneLetterPf_wirt_mul
-- name    : Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.wirt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:20:16.029481+00:00
-- url     : https://prove2.me/theorems/2ba34801-731f-5e92-b202-ea285ac58be1
-- title:
--   One Letter Pf: wirt mul
-- statement:
--   The One Letter Pf construction uses the wirt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L466-L473
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEOneLetterDens.lean#L466-L473

import Definitions.hex_09.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSE2
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_23.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEOneLetterDens
import Theorems.hex_77.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx1_An_wirt_mul
import Theorems.hex_d1.hex_4c.Thm_Formalism_FourierDecayAlt_P_NFRO_wirt_mul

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

theorem Formalism.FourierDecayAlt.P.CutSE.OneLetterPf.wirt_mul (b : Bool) {f g : ℂ → ℂ} {t : ℂ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    wirt b (fun s => f s * g s) t = wirt b f t * g t + f t * wirt b g t := by sorry

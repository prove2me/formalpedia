-- Prove2me | Theorems.hex_02.hex_7f.Thm_Formalism_FourierDecayAlt_P_PBN_lstN_full
-- name    : Formalism.FourierDecayAlt.P.PBN.lstN_full
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:53:21.341506+00:00
-- url     : https://prove2.me/theorems/027f5283-0a31-5935-a596-8d145cf08dfe
-- title:
--   PBN: lst N full
-- statement:
--   The PBN construction uses the lst N full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeNormPower.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/GaugeNormPower.lean#L35-L43

import Definitions.hex_5b.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellAction
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_14.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaugeNormPower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBN
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R

theorem Formalism.FourierDecayAlt.P.PBN.lstN_full (K : ℕ) (z : Fin K → ℝ) : lstN K K z = List.ofFn fun b => z (Fin.rev b) := by sorry

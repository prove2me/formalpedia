-- Prove2me | Theorems.hex_1e.hex_e7.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_eab_zero
-- name    : Formalism.FourierDecayAlt.P.Dx1.LZ.eab_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:41:16.734072+00:00
-- url     : https://prove2.me/theorems/1ee7fb74-693d-5909-b15b-f5b04a5eb72b
-- title:
--   LZ: eab zero
-- statement:
--   The LZ construction uses the eab zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L633-L635
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L633-L635

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.Dx1.LZ.eab_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    EabH H a b (0 : Matrix (Fin n) (Fin n) ℂ → E) = 0 := by sorry

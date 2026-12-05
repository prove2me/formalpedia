-- Prove2me | Theorems.hex_19.hex_d3.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_smul_in
-- name    : Formalism.FourierDecayAlt.P.Dx1.LZ.good_smul_in
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:41:08.769165+00:00
-- url     : https://prove2.me/theorems/19d35113-0da3-58c7-a1df-d9a61f1a772c
-- title:
--   LZ: good smul in
-- statement:
--   The LZ construction uses the good smul in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L554-L559
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ComponentFamilySettingOfSetting.lean#L554-L559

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
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem Formalism.FourierDecayAlt.P.Dx1.LZ.good_smul_in {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.Good k r 0 Set.univ T) {f : Mx k r → E}
    (hf : SmoothLev k r 0 Set.univ f) (c : ℂ) {x : Mx k r} (hx : x ∈ Glev k r 0 ∩ Set.univ) :
    T (fun y => c • f y) x = c • T f x := by sorry

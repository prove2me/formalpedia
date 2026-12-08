-- Prove2me | Theorems.hex_34.hex_97.Thm_GlobalTheory_ThetaTransform_RealSchwartz_continuous_mixedSpace_symm
-- name    : GlobalTheory.ThetaTransform.RealSchwartz.continuous_mixedSpace_symm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T01:43:18.757061+00:00
-- url     : https://prove2.me/theorems/349744b6-feb3-570d-bb19-58aee99c5707
-- title:
--   Real Schwartz: continuous mixed Space symm
-- statement:
--   The Real Schwartz construction uses the continuous mixed Space symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInverseThetaTransformOnRealTranslates.lean#L93-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzInverseThetaTransformOnRealTranslates.lean#L93-L117

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_f6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrandPeriodic
import Definitions.hex_67.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DerivativeClosedFunctionClassSmoothAndSchwartz
import Definitions.hex_e5.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzInverseThetaTransformOnRealTranslates
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransform GlobalTheory.ThetaTransform.RealSchwartz
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.ThetaTransform.RealSchwartz.continuous_mixedSpace_symm : Continuous (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm := by sorry

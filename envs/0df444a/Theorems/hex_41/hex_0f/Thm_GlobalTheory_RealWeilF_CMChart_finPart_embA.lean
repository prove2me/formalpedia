-- Prove2me | Theorems.hex_41.hex_0f.Thm_GlobalTheory_RealWeilF_CMChart_finPart_embA
-- name    : GlobalTheory.RealWeilF.CMChart.finPart_embA
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T07:10:17.422496+00:00
-- url     : https://prove2.me/theorems/410f57a0-40d6-5fe2-b086-dbfd02cc9db7
-- title:
--   CMChart: fin Part emb A
-- statement:
--   The CMChart construction uses the fin Part emb A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealChartAdeleTensorAdmissibleCMBase.lean#L57-L58

import Mathlib
import Definitions.hex_6f.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTopologicalRingAE
import Definitions.hex_63.hex_39.Def_Formalism_LocalToGlobal_NumberFieldFamilies_ThetaCB
import Definitions.hex_2a.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealChartAdeleTensorAdmissibleCMBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open GlobalTheory GlobalTheory.RealWeilF GlobalTheory.RealWeilF.CMChart
open Formalism.L2.Fam.ThC
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RealWeilF.CMChart.finPart_embA (e : E) (a : Ainf F) : finPartF F E (embA e a) = 0 := by sorry

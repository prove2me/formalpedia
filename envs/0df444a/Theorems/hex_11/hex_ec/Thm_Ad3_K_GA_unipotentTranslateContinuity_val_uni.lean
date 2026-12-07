-- Prove2me | Theorems.hex_11.hex_ec.Thm_Ad3_K_GA_unipotentTranslateContinuity_val_uni
-- name    : Ad3.K.GA.unipotentTranslateContinuity.val_uni
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:28.395825+00:00
-- url     : https://prove2.me/theorems/11ec6f18-5c57-57f1-bcc9-ddfa440d9461
-- title:
--   unipotent Translate Continuity: val uni
-- statement:
--   The unipotent Translate Continuity construction uses the val uni property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L157-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L157-L158

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_05.hex_bd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_HeisenbergLowerCommuteMiddle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.FourierWhittaker (vecDomain vecMeasure pair)
open scoped NumberField.AdeleRing
open Ad3 Ad3.K Ad3.K.GA Ad3.K.GA.unipotentTranslateContinuity
variable {K : Type} [Field K] [NumberField K]
local notation "𝔞" => algebraMap K 𝔸[K]

theorem Ad3.K.GA.unipotentTranslateContinuity.val_uni (x y z : 𝔸[K]) :
    ((uni x y z : G3K K) : Matrix (Fin 3) (Fin 3) 𝔸[K]) = !![1, x, y; 0, 1, z; 0, 0, 1] := by sorry

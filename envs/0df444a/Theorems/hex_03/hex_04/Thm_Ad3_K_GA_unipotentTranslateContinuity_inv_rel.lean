-- Prove2me | Theorems.hex_03.hex_04.Thm_Ad3_K_GA_unipotentTranslateContinuity_inv_rel
-- name    : Ad3.K.GA.unipotentTranslateContinuity.inv_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:23.424896+00:00
-- url     : https://prove2.me/theorems/03042f0e-70f9-5ec0-a80c-bd5657eb916d
-- title:
--   unipotent Translate Continuity: inv rel
-- statement:
--   The unipotent Translate Continuity construction uses the inv rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L187-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/HeisenbergLowerCommuteMiddle.lean#L187-L193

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

theorem Ad3.K.GA.unipotentTranslateContinuity.inv_rel (γ : GL (Fin 2) K) (i j : Fin 2) :
    𝔞 ((γ⁻¹).val i 0) * 𝔞 (γ.val 0 j) + 𝔞 ((γ⁻¹).val i 1) * 𝔞 (γ.val 1 j) =
      if i = j then 1 else 0 := by sorry

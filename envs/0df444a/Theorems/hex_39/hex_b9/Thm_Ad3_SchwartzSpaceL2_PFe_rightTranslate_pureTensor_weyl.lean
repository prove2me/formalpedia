-- Prove2me | Theorems.hex_39.hex_b9.Thm_Ad3_SchwartzSpaceL2_PFe_rightTranslate_pureTensor_weyl
-- name    : Ad3.SchwartzSpaceL2.PFe.rightTranslate_pureTensor_weyl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:05:12.737432+00:00
-- url     : https://prove2.me/theorems/39b9970e-e391-5968-8600-9d053be746cc
-- title:
--   PFe: right Translate pure Tensor weyl
-- statement:
--   The PFe construction uses the right Translate pure Tensor weyl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/SquareIntegrable/CharacterInverseIdentitySecond.lean#L37-L39

import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_e1.hex_b8.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_CharacterInverseIdentitySecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open scoped ValuativeRel
set_option linter.unusedSectionVars false
open Ad3 Ad3.SchwartzSpaceL2 Ad3.SchwartzSpaceL2.PFe
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem Ad3.SchwartzSpaceL2.PFe.rightTranslate_pureTensor_weyl (f g : F → ℂ) : rt (pt f g) (w0 : GL (Fin 2) F) = pt g (fun x => f (-x)) := by sorry

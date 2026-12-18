-- Prove2me | Theorems.hex_04.hex_cc.Thm_UpperTheory_CBC_GaloisActionOnAdeles_continuous_infEquiv
-- name    : UpperTheory.CBC.GaloisActionOnAdeles.continuous_infEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T09:58:53.062459+00:00
-- url     : https://prove2.me/theorems/04ccece5-7564-5d11-adb7-7ad801e0068a
-- title:
--   Galois Action On Adeles: continuous inf Equiv
-- statement:
--   The Galois Action On Adeles construction uses the continuous inf Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L97-L99

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_cd.hex_74.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSGalAdEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep UpperTheory.V.Af
open UpperTheory UpperTheory.CBC UpperTheory.CBC.GaloisActionOnAdeles
variable {M : Type} [Field M]

theorem UpperTheory.CBC.GaloisActionOnAdeles.continuous_infEquiv (σ : M ≃+* M) : Continuous (infEquiv σ) := by sorry

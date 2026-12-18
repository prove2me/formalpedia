-- Prove2me | Theorems.hex_00.hex_d1.Thm_UpperTheory_CBC_GaloisActionOnAdeles_continuous_locEquiv
-- name    : UpperTheory.CBC.GaloisActionOnAdeles.continuous_locEquiv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T10:40:22.265061+00:00
-- url     : https://prove2.me/theorems/00d1fc7a-c7a3-5364-aa70-8342be9c1480
-- title:
--   Galois Action On Adeles: continuous loc Equiv
-- statement:
--   The Galois Action On Adeles construction uses the continuous loc Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L90-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/PSGalAdEx.lean#L90-L91

import Definitions.hex_87.hex_94.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_SConjSpaceC
import Definitions.hex_5d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDefiniteUnitaryDoubleCosets
import Definitions.hex_cd.hex_74.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_PSGalAdEx
import Theorems.hex_76.hex_42.Thm_Formalism_L2_SG_Pf_WuDec_locEquiv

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

theorem UpperTheory.CBC.GaloisActionOnAdeles.continuous_locEquiv (σ : M ≃+* M) (w : InfinitePlace M) : Continuous (locEquiv σ w) := by sorry

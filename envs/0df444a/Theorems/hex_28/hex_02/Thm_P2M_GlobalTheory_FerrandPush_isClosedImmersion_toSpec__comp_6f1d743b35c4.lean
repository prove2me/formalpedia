-- Prove2me | Theorems.hex_28.hex_02.Thm_P2M_GlobalTheory_FerrandPush_isClosedImmersion_toSpec__comp_6f1d743b35c4
-- name    : P2M_GlobalTheory_FerrandPush_isClosedImmersion_toSpec__comp_6f1d743b35c4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:29:28.645078+00:00
-- url     : https://prove2.me/theorems/28021bea-aa41-5fa4-aeba-d3bf46094ea1
-- title:
--   P2 M Global Theory Ferrand Push is Closed Immersion to Spec  comp 6f1d743b35c4: P2 M Global Theory Ferrand Push is Closed Immersion to Spec  comp 6f1d743b35c4
-- statement:
--   The P2 M Global Theory Ferrand Push is Closed Immersion to Spec  comp 6f1d743b35c4 construction uses the P2 M Global Theory Ferrand Push is Closed Immersion to Spec  comp 6f1d743b35c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutData.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushoutData.lean#L20-L25

import Mathlib
import Definitions.hex_ae.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSchemeOfThickenings
import Definitions.hex_f3.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreimageUpOpen
import Definitions.hex_00.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlueToLocallyDirectedColimitOfBasisStatement
import Definitions.hex_45.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionSurjectivePreimageStatement
import Definitions.hex_9c.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyDirectedOfBasisStatement
import Definitions.hex_7d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionSpecMapOfThickeningStatement
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackConeFstSndRingNilpotentStatement
import Definitions.hex_3b.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResSurjectiveNilpotentKerStatement
import Definitions.hex_85.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodMemStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FerrandPushoutGoodBasicOpenStatement
import Definitions.hex_ea.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocalizationAwayFibStatement
import Definitions.hex_85.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqOfFactorStatement
import Definitions.hex_2b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushoutData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
open GlobalTheory GlobalTheory.FerrandPush
set_option backward.isDefEq.respectTransparency false

theorem P2M_GlobalTheory_FerrandPush_isClosedImmersion_toSpec__comp_6f1d743b35c4 {X : Scheme.{0}} (O : X.Opens) (hO : IsAffineOpen O)
    {A : CommRingCat.{0}} (q : A ⟶ Γ(X, O)) (h : Function.Surjective q.hom) :
    IsClosedImmersion (O.toSpecΓ ≫ Spec.map q) := by sorry

alias «GlobalTheory».«FerrandPush».«isClosedImmersion_toSpecΓ_comp» := P2M_GlobalTheory_FerrandPush_isClosedImmersion_toSpec__comp_6f1d743b35c4

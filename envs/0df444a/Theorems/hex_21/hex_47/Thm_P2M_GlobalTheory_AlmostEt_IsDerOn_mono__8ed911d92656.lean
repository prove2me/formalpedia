-- Prove2me | Theorems.hex_21.hex_47.Thm_P2M_GlobalTheory_AlmostEt_IsDerOn_mono__8ed911d92656
-- name    : P2M_GlobalTheory_AlmostEt_IsDerOn_mono__8ed911d92656
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:48:47.301934+00:00
-- url     : https://prove2.me/theorems/2147e5f3-124d-51d5-b640-ef9068c4f9b0
-- title:
--   P2 M Global Theory Almost Et Is Der On mono  8ed911d92656: P2 M Global Theory Almost Et Is Der On mono  8ed911d92656
-- statement:
--   The P2 M Global Theory Almost Et Is Der On mono  8ed911d92656 construction uses the P2 M Global Theory Almost Et Is Der On mono  8ed911d92656 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionZetaDerivationModIntegralClosure.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsTowerUnionZetaDerivationModIntegralClosure.lean#L17-L19

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_15.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnISupOfCompatible
import Definitions.hex_f9.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationTowerLevelAlgebraPrescribedStatement
import Definitions.hex_0d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTowerUnionZetaDerivationModIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
variable {A S M : Type*} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]

theorem P2M_GlobalTheory_AlmostEt_IsDerOn_mono__8ed911d92656 {B C : Subalgebra A S} {D : S → M} (h : IsDerOn C D) (hBC : B ≤ C) :
    IsDerOn B D := by sorry

alias «GlobalTheory».«AlmostEt».«IsDerOn».«mono'» := P2M_GlobalTheory_AlmostEt_IsDerOn_mono__8ed911d92656

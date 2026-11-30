-- Prove2me | Theorems.hex_2d.hex_5a.Thm_GlobalTheory_T_derivationOn_adjoin_mem_span_image
-- name    : GlobalTheory.T.derivationOn_adjoin_mem_span_image
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:16:32.181595+00:00
-- url     : https://prove2.me/theorems/2d5a03ad-3df1-5b8b-b9f8-25011b2f35b7
-- title:
--   T: derivation On adjoin mem span image
-- statement:
--   The T construction uses the derivation On adjoin mem span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnAdjoinMemSpanImageStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DerivationOnAdjoinMemSpanImageStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImage
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_1f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationOnAdjoinMemSpanImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.derivationOn_adjoin_mem_span_image : ∀ (A S M : Type) [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M] (s : Set S) (D : S → M), IsDerOn (Algebra.adjoin A s) D → ∀ x ∈ Algebra.adjoin A s, D x ∈ Submodule.span S (D '' s) := by sorry

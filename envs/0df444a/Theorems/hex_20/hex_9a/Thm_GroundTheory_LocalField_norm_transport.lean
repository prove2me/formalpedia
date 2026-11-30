-- Prove2me | Theorems.hex_20.hex_9a.Thm_GroundTheory_LocalField_norm_transport
-- name    : GroundTheory.LocalField.norm_transport
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:56.944751+00:00
-- url     : https://prove2.me/theorems/209a5355-07f5-534b-830d-8793c9c14160
-- title:
--   Local Field: norm transport
-- statement:
--   The Local Field construction uses the norm transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinTransport.lean#L67-L68

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel
variable {K K' A B : Type*} [Field K] [Field K'] [Field A] [Field B] [Algebra K A] [Algebra K' B]
  (e : K ≃+* K') (f : A ≃+* B) (hf : ∀ x : K, f (algebraMap K A x) = algebraMap K' B (e x))
include hf

theorem GroundTheory.LocalField.norm_transport (a : A) : e (Algebra.norm K a) = Algebra.norm K' (f a) := by sorry

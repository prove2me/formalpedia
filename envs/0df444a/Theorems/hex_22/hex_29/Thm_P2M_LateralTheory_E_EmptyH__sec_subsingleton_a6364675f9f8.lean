-- Prove2me | Theorems.hex_22.hex_29.Thm_P2M_LateralTheory_E_EmptyH__sec_subsingleton_a6364675f9f8
-- name    : P2M_LateralTheory_E_EmptyH__sec_subsingleton_a6364675f9f8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:03:21.549207+00:00
-- url     : https://prove2.me/theorems/2229aea8-538b-5c19-b58f-c4fb27119a49
-- title:
--   P2 M Lateral Theory E Empty H  sec subsingleton a6364675f9f8: P2 M Lateral Theory E Empty H  sec subsingleton a6364675f9f8
-- statement:
--   The P2 M Lateral Theory E Empty H  sec subsingleton a6364675f9f8 construction uses the P2 M Lateral Theory E Empty H  sec subsingleton a6364675f9f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyH2.lean#L8-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EmptyH2.lean#L8-L11

import Definitions.hex_5e.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_InjStepPf
import Definitions.hex_ce.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_EmptyH2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.ZLGPf
open LateralTheory LateralTheory.E LateralTheory.E.EmptyH₂

theorem P2M_LateralTheory_E_EmptyH__sec_subsingleton_a6364675f9f8 {R : Type} [CommRing R] (F : Shv R) (Y : Scheme.{0}) [IsEmpty Y] :
    Subsingleton (Sec F Y) := by sorry

alias «LateralTheory».«E».«EmptyH₂».«sec_subsingleton» := P2M_LateralTheory_E_EmptyH__sec_subsingleton_a6364675f9f8

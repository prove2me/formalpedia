-- Prove2me | Theorems.hex_32.hex_78.Thm_LateralTheory_EtaleFoundations_restr_isRightAdjoint
-- name    : LateralTheory.EtaleFoundations.restr_isRightAdjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:33:22.517073+00:00
-- url     : https://prove2.me/theorems/32782f60-2e37-5e2e-ac9d-f35089164a5a
-- title:
--   Etale Foundations: restr is Right Adjoint
-- statement:
--   The Etale Foundations construction uses the restr is Right Adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafRestrictScalarsFunctorExactOfAdjoints.lean#L7-L11

import Definitions.hex_ef.hex_c0.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsResolutionHomExistsOfEx
import Definitions.hex_d8.hex_52.Def_Development_EtaleCohomology_TateTwists_EtaleSheafRestrictScalarsFunctorExactOfAdjoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.restr_isRightAdjoint (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) :
    (restr φ).IsRightAdjoint := by sorry

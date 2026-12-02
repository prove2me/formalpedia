-- Prove2me | Theorems.hex_48.hex_1b.Thm_LateralTheory_E_LocTensorPf_locHom_of_int
-- name    : LateralTheory.E.LocTensorPf.locHom_of_int
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:10.613312+00:00
-- url     : https://prove2.me/theorems/481bbb09-2573-502a-aaa1-0e6d4241f02e
-- title:
--   Loc Tensor Pf: loc Hom of int
-- statement:
--   The Loc Tensor Pf construction uses the loc Hom of int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L74-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocTensorPf.lean#L74-L84

import Definitions.hex_a0.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_SHTensorPf
import Definitions.hex_24.hex_91.Def_Development_EtaleCohomology_EtaleSheaves_LocTensorPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LocTensorPf
open IsLocalRing

theorem LateralTheory.E.LocTensorPf.locHom_of_int {A B : Type} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (b : A →+* B)
    (hb : b.IsIntegral) : IsLocalHom b := by sorry

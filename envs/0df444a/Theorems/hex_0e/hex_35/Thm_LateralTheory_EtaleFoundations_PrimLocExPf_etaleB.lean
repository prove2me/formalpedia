-- Prove2me | Theorems.hex_0e.hex_35.Thm_LateralTheory_EtaleFoundations_PrimLocExPf_etaleB
-- name    : LateralTheory.EtaleFoundations.PrimLocExPf.etaleB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:31:32.438964+00:00
-- url     : https://prove2.me/theorems/0e35926d-d0f7-5959-bb92-c084fbf06bf1
-- title:
--   Prim Loc Ex Pf: etale B
-- statement:
--   The Prim Loc Ex Pf construction uses the etale B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder.lean#L66-L70

import Definitions.hex_f6.hex_79.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertib
import Definitions.hex_8d.hex_26.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsPrimitiveRootOfUnityOfInvertibleOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.PrimLocExPf

theorem LateralTheory.EtaleFoundations.PrimLocExPf.etaleB (A : Type) [CommRing A] (q : ℕ) [NeZero q] (hq : IsUnit (q : A)) :
    Algebra.Etale A (AdjoinRoot (cyc A q)) := by sorry

-- Prove2me | Theorems.hex_12.hex_51.Thm_LateralTheory_E_LeafSecInjPf_secInj
-- name    : LateralTheory.E.LeafSecInjPf.secInj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:59:11.290071+00:00
-- url     : https://prove2.me/theorems/12511365-752f-5e89-afe5-9ef41150c6a7
-- title:
--   Leaf Sec Inj Pf: sec Inj
-- statement:
--   The Leaf Sec Inj Pf construction uses the sec Inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecInjPf.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSecInjPf.lean#L28-L32

import Definitions.hex_f8.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_LeafTensQIsoPf
import Definitions.hex_ec.hex_fc.Def_Development_EtaleCohomology_EtaleSheaves_LeafSecInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafSecInjPf
universe u v w

theorem LateralTheory.E.LeafSecInjPf.secInj (R : Type) [CommRing R] (F : Shv R) (hF : Injective F) (U : Scheme.{0}) :
    Injective ((sheafToPresheaf Scheme.etaleTopology.{0} (ModuleCat.{1} (ULift.{1} R)) ⋙
      (evaluation _ _).obj (op U)).obj F) := by sorry

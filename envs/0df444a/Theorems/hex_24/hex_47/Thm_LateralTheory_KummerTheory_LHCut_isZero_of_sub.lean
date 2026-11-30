-- Prove2me | Theorems.hex_24.hex_47.Thm_LateralTheory_KummerTheory_LHCut_isZero_of_sub
-- name    : LateralTheory.KummerTheory.LHCut.isZero_of_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:26:28.680617+00:00
-- url     : https://prove2.me/theorems/2447fc18-04aa-598e-945f-460b070ba057
-- title:
--   LHCut: is Zero of sub
-- statement:
--   The LHCut construction uses the is Zero of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeCxPf.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeCxPf.lean#L23-L27

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_18.hex_71.Def_Development_EtaleCohomology_KummerTheory_ConeCxPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.LHCut

theorem LateralTheory.KummerTheory.LHCut.isZero_of_sub {Λ : Type} [CommRing Λ] {S : Scheme.{0}} (F : SlShv Λ S)
    (h : ∀ U : Over S, Subsingleton (F.obj.obj (op U))) : IsZero F := by sorry

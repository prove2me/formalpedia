-- Prove2me | Theorems.hex_2a.hex_11.Thm_LateralTheory_KummerTheory_TwSecPfGamma_henselian_of_equiv
-- name    : LateralTheory.KummerTheory.TwSecPfGamma.henselian_of_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:22:45.086061+00:00
-- url     : https://prove2.me/theorems/2a11ac1f-d224-53e8-8994-ef2f0733443a
-- title:
--   Tw Sec Pf Gamma: henselian of equiv
-- statement:
--   The Tw Sec Pf Gamma construction uses the henselian of equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L20-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/TwSecPfGamma.lean#L20-L39

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_48.hex_de.Def_Development_EtaleCohomology_KummerTheory_TwSecPfGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.TwSecPfGamma

theorem LateralTheory.KummerTheory.TwSecPfGamma.henselian_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) [hA : HenselianLocalRing A] :
    HenselianLocalRing B := by sorry

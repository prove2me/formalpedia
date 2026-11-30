-- Prove2me | Theorems.hex_3e.hex_c5.Thm_LateralTheory_KummerTheory_ConeAlgPf_sres_zero
-- name    : LateralTheory.KummerTheory.ConeAlgPf.sres_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:08.599134+00:00
-- url     : https://prove2.me/theorems/3ec51e3f-e60e-569d-ae1c-6714baa33ecb
-- title:
--   Cone Alg Pf: sres zero
-- statement:
--   The Cone Alg Pf construction uses the sres zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L58-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L58-L58

import Definitions.hex_9a.hex_cf.Def_Development_EtaleCohomology_KummerTheory_FinalTheorems
import Definitions.hex_a3.hex_52.Def_Development_EtaleCohomology_KummerTheory_ConeAlgPf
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
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ConeAlgPf
open LateralTheory.KummerTheory.LHCut
variable {Λ : Type} [CommRing Λ]

theorem LateralTheory.KummerTheory.ConeAlgPf.sres_zero {F : Shv Λ} {V U : Scheme.{0}} (g : V ⟶ U) : Sec.res g (0 : Sec F U) = 0 := by sorry

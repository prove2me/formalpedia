-- Prove2me | Theorems.hex_16.hex_af.Thm_LateralTheory_KummerTheory_ConeAlgPf_usmul_map
-- name    : LateralTheory.KummerTheory.ConeAlgPf.usmul_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:04.807152+00:00
-- url     : https://prove2.me/theorems/16af80bf-904a-57e0-9973-1dda7ba1d161
-- title:
--   Cone Alg Pf: usmul map
-- statement:
--   The Cone Alg Pf construction uses the usmul map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L65-L67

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
variable {I J K : Cx Λ} {r : ℕ → ℕ} {M : ℕ}

theorem LateralTheory.KummerTheory.ConeAlgPf.usmul_map {F G : Shv Λ} (φ : F ⟶ G) {U : Scheme.{0}} (u : ℤˣ) (a : Sec F U) :
    Sec.map φ (u • a) = u • Sec.map φ a := by sorry

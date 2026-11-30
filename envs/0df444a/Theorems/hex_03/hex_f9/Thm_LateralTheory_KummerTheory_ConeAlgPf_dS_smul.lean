-- Prove2me | Theorems.hex_03.hex_f9.Thm_LateralTheory_KummerTheory_ConeAlgPf_dS_smul
-- name    : LateralTheory.KummerTheory.ConeAlgPf.dS_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:01.043058+00:00
-- url     : https://prove2.me/theorems/03f97432-c232-5d72-91ba-842e4143afeb
-- title:
--   Cone Alg Pf: d S smul
-- statement:
--   The Cone Alg Pf construction uses the d S smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L78-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L78-L81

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

theorem LateralTheory.KummerTheory.ConeAlgPf.dS_smul (n m : ℤ) {U : Scheme.{0}} (c : ULift.{1} Λ) (b : FinalTheorems J r M n U) : dS n m (c • b) = c • dS n m b := by sorry

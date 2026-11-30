-- Prove2me | Theorems.hex_16.hex_19.Thm_LateralTheory_KummerTheory_ConeAlgPf_smap_comp
-- name    : LateralTheory.KummerTheory.ConeAlgPf.smap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:27:07.800121+00:00
-- url     : https://prove2.me/theorems/161953ec-2c06-5ca8-9816-d863a239bbf9
-- title:
--   Cone Alg Pf: smap comp
-- statement:
--   The Cone Alg Pf construction uses the smap comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ConeAlgPf.lean#L21-L22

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

theorem LateralTheory.KummerTheory.ConeAlgPf.smap_comp {F G H : Shv Λ} (φ : F ⟶ G) (ψ : G ⟶ H) {U : Scheme.{0}} (a : Sec F U) :
    Sec.map ψ (Sec.map φ a) = Sec.map (φ ≫ ψ) a := by sorry

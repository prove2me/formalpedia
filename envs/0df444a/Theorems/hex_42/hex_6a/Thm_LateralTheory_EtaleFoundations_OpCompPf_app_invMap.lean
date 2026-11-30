-- Prove2me | Theorems.hex_42.hex_6a.Thm_LateralTheory_EtaleFoundations_OpCompPf_app_invMap
-- name    : LateralTheory.EtaleFoundations.OpCompPf.app_invMap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:12.758137+00:00
-- url     : https://prove2.me/theorems/426a7708-c32c-5822-ba14-470533872e0f
-- title:
--   Op Comp Pf: app inv Map
-- statement:
--   The Op Comp Pf construction uses the app inv Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleCohomologyOperationCompOfImageSpec.lean#L48-L51

import Definitions.hex_2c.hex_09.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapCompCompatible
import Definitions.hex_db.hex_b3.Def_Development_EtaleCohomology_TateTwists_EtaleCohomologyOperationCompOfImageSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
open LateralTheory.EtaleFoundations.OpCompPf

theorem LateralTheory.EtaleFoundations.OpCompPf.app_invMap {S R : Type} [CommRing S] [CommRing R] {I : Cx S} {J : Cx R} (ρ : SemiMap I J)
    (hb : ∀ (U : Scheme.{0}) (s : ℤ), Function.Bijective (ρ.app U s)) (U : Scheme.{0}) (s : ℤ) (a : Sec (I.X s) U) :
    (invMap ρ hb).app U s (ρ.app U s a) = a := by sorry

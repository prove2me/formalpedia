-- Prove2me | Theorems.hex_14.hex_07.Thm_GlobalTheory_BSP_StrictIndep_map_span_pair
-- name    : GlobalTheory.BSP.StrictIndep.map_span_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T07:10:59.507217+00:00
-- url     : https://prove2.me/theorems/14076aa4-6c6d-5bea-b29a-2597baab3a7a
-- title:
--   Strict Indep: map span pair
-- statement:
--   The Strict Indep construction uses the map span pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L13-L16

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StrictIndep
variable {S A : Type} [CommRing S] [CommRing A]

theorem GlobalTheory.BSP.StrictIndep.map_span_pair (s : S →+* A) (x y : S) :
    (Ideal.span {x} ⊔ Ideal.span {y}).map s = Ideal.span ({s x, s y} : Set A) := by sorry

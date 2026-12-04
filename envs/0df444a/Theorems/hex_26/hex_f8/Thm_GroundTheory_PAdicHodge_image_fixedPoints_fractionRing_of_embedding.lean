-- Prove2me | Theorems.hex_26.hex_f8.Thm_GroundTheory_PAdicHodge_image_fixedPoints_fractionRing_of_embedding
-- name    : GroundTheory.PAdicHodge.image_fixedPoints_fractionRing_of_embedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T15:11:34.20319+00:00
-- url     : https://prove2.me/theorems/26f82f74-fa7e-51c7-890b-66c224249f95
-- title:
--   PAdic Hodge: image fixed Points fraction Ring of embedding
-- statement:
--   The PAdic Hodge construction uses the image fixed Points fraction Ring of embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFixed.lean#L15-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/BCrisEigenFixed.lean#L15-L42

import Mathlib
import Definitions.hex_e5.hex_87.Def_GroundTheory_PAdicHodge_BCrisNewton
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_10.hex_d2.Def_GroundTheory_PAdicHodge_BCrisEigenFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
variable {G B E : Type*} [Group G] [CommRing B] [IsDomain B] [MulSemiringAction G B] [Field E]
  [MulSemiringAction G E]

theorem GroundTheory.PAdicHodge.image_fixedPoints_fractionRing_of_embedding (ι : B →+* E) (hι : Function.Injective ι)
    (hequiv : ∀ (g : G) (b : B), ι (g • b) = g • ι b)
    (hfix : ∀ a b : B, b ≠ 0 → (∀ g : G, g • (ι a / ι b) = ι a / ι b) →
      ∃ y : B, (∀ g : G, g • y = y) ∧ ι y = ι a / ι b) :
    letI := IsFractionRing.mulSemiringAction G B (FractionRing B)
    algebraMap B (FractionRing B) '' MulAction.fixedPoints G B =
      MulAction.fixedPoints G (FractionRing B) := by sorry

-- Prove2me | Theorems.hex_32.hex_10.Thm_Formalism_MainNotions_Gaps_RN_length_pi_span_quot
-- name    : Formalism.MainNotions.Gaps.RN.length_pi_span_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:13:19.86563+00:00
-- url     : https://prove2.me/theorems/3210f885-54eb-4c45-96d3-3ac37963e935
-- title:
--   RN: length pi span quot
-- statement:
--   The RN construction uses the length pi span quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L89-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L89-L161

import Definitions.hex_60.hex_8e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
import Definitions.hex_67.hex_71.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.RN
open TensorProduct IsLocalRing IsDiscreteValuationRing
open Classical

theorem Formalism.MainNotions.Gaps.RN.length_pi_span_quot (A O : Type*) [CommRing A] [CommRing O] [Algebra A O] (ι : Type*) [Fintype ι]
    (N : Submodule A (ι → A)) :
    Module.length O ((ι → O) ⧸ Submodule.span O ((fun x : ι → A => algebraMap A O ∘ x) '' (N : Set (ι → A)))) =
      Module.length O (O ⊗[A] ((ι → A) ⧸ N)) := by sorry

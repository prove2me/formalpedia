-- Prove2me | Theorems.hex_24.hex_32.Thm_UpperTheory_Esk_FormsStableLemmas_holomorphic_on_half_plane_finset_sum
-- name    : UpperTheory.Esk.FormsStableLemmas.holomorphic_on_half_plane_finset_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:53.538533+00:00
-- url     : https://prove2.me/theorems/2432fb52-b8fd-5441-aa50-06749041d65d
-- title:
--   Forms Stable Lemmas: holomorphic on half plane finset sum
-- statement:
--   The Forms Stable Lemmas construction uses the holomorphic on half plane finset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HolomorphicOnHalfPlaneFinsetSum.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HolomorphicOnHalfPlaneFinsetSum.lean#L15-L19

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_00.hex_ec.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HolomorphicOnHalfPlaneFinsetSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open UpperTheory UpperTheory.Esk UpperTheory.Esk.FormsStableLemmas
open UpperTheory.Esk

theorem UpperTheory.Esk.FormsStableLemmas.holomorphic_on_half_plane_finset_sum {ι : Type} (s : Finset ι) (g : ι → P → ℂ) (h : ∀ i ∈ s, Hol1 (g i)) :
    Hol1 (fun t => ∑ i ∈ s, g i t) := by sorry
